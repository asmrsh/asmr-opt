#include <cuda_runtime.h>

#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

constexpr int max_jobs = 256;
constexpr int max_pool = 128;
constexpr int max_registers = 4;
constexpr int samples = 8;
constexpr int max_candidates = 1 + max_pool + max_pool * max_pool + max_pool * max_pool * max_pool;
constexpr int max_words = (max_candidates + 31) / 32;

enum Op { Mov32, Mov64, Not, Reverse, Swap, Lea };

struct Instruction {
    int op, src, dst, disp;
};

struct Job {
    int length, count, limit, offset;
    Instruction before[8];
    Instruction pool[max_pool];
};

static void check(cudaError_t error) {
    if (error != cudaSuccess) throw std::runtime_error(cudaGetErrorString(error));
}

static Instruction read_instruction() {
    Instruction i{};
    if (!(std::cin >> i.op >> i.src >> i.dst >> i.disp) ||
        i.op < Mov32 || i.op > Lea || i.src < 0 || i.src >= max_registers || i.dst < 0 || i.dst >= max_registers)
        throw std::runtime_error("invalid CUDA instruction input");
    return i;
}

__device__ void execute(Instruction i, uint64_t (&r)[max_registers]) {
    uint64_t value = r[i.src];
    switch (i.op) {
        case Mov32: r[i.dst] = uint32_t(value); break;
        case Mov64: r[i.dst] = value; break;
        case Not: r[i.dst] = ~value; break;
        case Reverse:
            r[i.dst] = (uint64_t(__byte_perm(uint32_t(value), 0, 0x0123)) << 32) |
                       __byte_perm(uint32_t(value >> 32), 0, 0x0123);
            break;
        case Swap: r[i.src] = r[i.dst]; r[i.dst] = value; break;
        case Lea: r[i.dst] = value + uint64_t(int64_t(i.disp)); break;
    }
}

__device__ uint64_t sample(int test, int reg) {
    if (test == 0) return 0;
    if (test == 1) return ~uint64_t(reg);
    uint64_t x = 0x9e3779b97f4a7c15ULL * (max_registers * test + reg);
    x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}

__host__ __device__ int candidate_count(const Job &job) {
    int count = 1;
    int width = 1;
    for (int depth = 1; depth <= job.limit; ++depth) {
        width *= job.count;
        count += width;
    }
    return count;
}

__device__ void execute_candidate(const Job &job, int id, uint64_t (&r)[max_registers]) {
    if (id == 0) return;
    if (--id < job.count) {
        execute(job.pool[id], r);
        return;
    }
    id -= job.count;
    int pairs = job.count * job.count;
    if (id >= pairs) {
        id -= pairs;
        execute(job.pool[id / pairs], r);
        id %= pairs;
    }
    execute(job.pool[id / job.count], r);
    execute(job.pool[id % job.count], r);
}

__global__ void filter(const Job *jobs, uint32_t *matches) {
    const Job &job = jobs[blockIdx.x];
    __shared__ uint64_t expected[samples][max_registers];
    if (threadIdx.x < samples) {
        uint64_t registers[max_registers];
        for (int r = 0; r < max_registers; ++r) registers[r] = sample(threadIdx.x, r);
        for (int i = 0; i < job.length; ++i) execute(job.before[i], registers);
        for (int r = 0; r < max_registers; ++r) expected[threadIdx.x][r] = registers[r];
    }
    __syncthreads();

    int count = candidate_count(job);
    for (int word = threadIdx.x / 32; word < (count + 31) / 32; word += blockDim.x / 32) {
        int id = word * 32 + threadIdx.x % 32;
        bool equal = id < count;
        for (int test = 0; equal && test < samples; ++test) {
            uint64_t registers[max_registers];
            for (int r = 0; r < max_registers; ++r) registers[r] = sample(test, r);
            execute_candidate(job, id, registers);
            for (int r = 0; r < max_registers; ++r) equal &= registers[r] == expected[test][r];
        }
        uint32_t ballot = __ballot_sync(0xffffffff, equal);
        if (threadIdx.x % 32 == 0) matches[job.offset + word] = ballot;
    }
}

int main() {
    try {
        int device;
        cudaDeviceProp properties{};
        check(cudaGetDevice(&device));
        check(cudaGetDeviceProperties(&properties, device));
        Job *device_jobs;
        uint32_t *device_matches;
        check(cudaMalloc(&device_jobs, max_jobs * sizeof(Job)));
        check(cudaMalloc(&device_matches, max_jobs * max_words * sizeof(uint32_t)));
        std::vector<Job> jobs(max_jobs);
        std::vector<uint32_t> matches(max_jobs * max_words);
        std::cout << "READY " << properties.name << std::endl;
        int count;
        uint64_t total_jobs = 0, total_candidates = 0;
        while (std::cin >> count && count != 0) {
            if (count < 0 || count > max_jobs) throw std::runtime_error("invalid CUDA batch size");
            int words = 0;
            for (int j = 0; j < count; ++j) {
                Job &job = jobs[j];
                if (!(std::cin >> job.length >> job.count >> job.limit) ||
                    job.length < 1 || job.length > 8 || job.count < 0 || job.count > max_pool ||
                    job.limit < 0 || job.limit > 3 || job.limit >= job.length)
                    throw std::runtime_error("invalid CUDA window");
                for (int i = 0; i < job.length; ++i) job.before[i] = read_instruction();
                for (int i = 0; i < job.count; ++i) job.pool[i] = read_instruction();
                int candidates = candidate_count(job);
                job.offset = words;
                words += (candidates + 31) / 32;
                total_candidates += candidates;
            }
            check(cudaMemcpy(device_jobs, jobs.data(), count * sizeof(Job), cudaMemcpyHostToDevice));
            filter<<<count, 128>>>(device_jobs, device_matches);
            check(cudaGetLastError());
            check(cudaMemcpy(matches.data(), device_matches, words * sizeof(uint32_t), cudaMemcpyDeviceToHost));
            for (int j = 0; j < count; ++j) {
                std::cout << 'M';
                int count_words = (candidate_count(jobs[j]) + 31) / 32;
                for (int word = 0; word < count_words; ++word) {
                    uint32_t mask = matches[jobs[j].offset + word];
                    while (mask != 0) {
                        std::cout << ' ' << word * 32 + __builtin_ctz(mask);
                        mask &= mask - 1;
                    }
                }
                std::cout << '\n';
            }
            std::cout.flush();
            total_jobs += count;
        }
        check(cudaFree(device_matches));
        check(cudaFree(device_jobs));
        std::cerr << "CUDA screened " << total_candidates << " candidates across "
                  << total_jobs << " windows\n";
        return 0;
    } catch (const std::exception &error) {
        std::cerr << "asmr-opt-gpu: " << error.what() << '\n';
        return 1;
    }
}
