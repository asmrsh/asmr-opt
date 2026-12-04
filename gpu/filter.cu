#include <cuda_runtime.h>

#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

constexpr int max_jobs = 256;
constexpr int max_pool = 64;
constexpr int max_candidates = 1 + max_pool + max_pool * max_pool;

enum Op { Mov32, Mov64, Not, Reverse, Swap, Lea };

struct Instruction {
    int op, src, dst, disp;
};

struct Job {
    int length, count;
    Instruction before[4];
    Instruction pool[max_pool];
};

static void check(cudaError_t error) {
    if (error != cudaSuccess) throw std::runtime_error(cudaGetErrorString(error));
}

static Instruction read_instruction() {
    Instruction i{};
    if (!(std::cin >> i.op >> i.src >> i.dst >> i.disp) ||
        i.op < Mov32 || i.op > Lea || i.src < 0 || i.src >= 3 || i.dst < 0 || i.dst >= 3)
        throw std::runtime_error("invalid CUDA instruction input");
    return i;
}

__device__ void execute(Instruction i, uint64_t (&r)[3]) {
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
    uint64_t x = 0x9e3779b97f4a7c15ULL * (3 * test + reg);
    x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}

__host__ __device__ int candidate_count(const Job &job) {
    return 1 + job.count + (job.length > 2 ? job.count * job.count : 0);
}

__global__ void filter(const Job *jobs, unsigned char *matches) {
    const Job &job = jobs[blockIdx.x];
    for (int id = threadIdx.x; id < candidate_count(job); id += blockDim.x) {
        bool equal = true;
        for (int test = 0; equal && test < 8; ++test) {
            uint64_t original[3], rewrite[3];
            for (int r = 0; r < 3; ++r) original[r] = rewrite[r] = sample(test, r);
            for (int i = 0; i < job.length; ++i) execute(job.before[i], original);
            if (id > 0 && id <= job.count) {
                execute(job.pool[id - 1], rewrite);
            } else if (id > job.count) {
                int pair = id - job.count - 1;
                execute(job.pool[pair / job.count], rewrite);
                execute(job.pool[pair % job.count], rewrite);
            }
            equal = original[0] == rewrite[0] && original[1] == rewrite[1] &&
                    original[2] == rewrite[2];
        }
        matches[blockIdx.x * max_candidates + id] = equal;
    }
}

int main() {
    try {
        int device;
        cudaDeviceProp properties{};
        check(cudaGetDevice(&device));
        check(cudaGetDeviceProperties(&properties, device));
        Job *device_jobs;
        unsigned char *device_matches;
        check(cudaMalloc(&device_jobs, max_jobs * sizeof(Job)));
        check(cudaMalloc(&device_matches, max_jobs * max_candidates));
        std::vector<Job> jobs(max_jobs);
        std::vector<unsigned char> matches(max_jobs * max_candidates);
        std::cout << "READY " << properties.name << std::endl;
        int count;
        uint64_t total_jobs = 0, total_candidates = 0;
        while (std::cin >> count && count != 0) {
            if (count < 0 || count > max_jobs) throw std::runtime_error("invalid CUDA batch size");
            for (int j = 0; j < count; ++j) {
                Job &job = jobs[j];
                if (!(std::cin >> job.length >> job.count) ||
                    job.length < 2 || job.length > 4 || job.count < 0 || job.count > max_pool)
                    throw std::runtime_error("invalid CUDA window");
                for (int i = 0; i < job.length; ++i) job.before[i] = read_instruction();
                for (int i = 0; i < job.count; ++i) job.pool[i] = read_instruction();
                total_candidates += candidate_count(job);
            }
            check(cudaMemcpy(device_jobs, jobs.data(), count * sizeof(Job), cudaMemcpyHostToDevice));
            filter<<<count, 128>>>(device_jobs, device_matches);
            check(cudaGetLastError());
            check(cudaMemcpy(matches.data(), device_matches, count * max_candidates, cudaMemcpyDeviceToHost));
            for (int j = 0; j < count; ++j) {
                std::cout << 'M';
                for (int id = 0; id < candidate_count(jobs[j]); ++id)
                    if (matches[j * max_candidates + id]) std::cout << ' ' << id;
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
