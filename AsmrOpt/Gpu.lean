import AsmrOpt.Discovery

namespace AsmrOpt
namespace Gpu

private def regIndex (window : Discovery.Window) (reg : Reg) : Nat :=
  window.registers.idxOf reg

private def encode (window : Discovery.Window) (i : Instr) : IO String := do
  let index := regIndex window
  let (opcode, src, dst, disp) ← match i with
    | .mov .w32 a b => pure (0, a, b, 0)
    | .mov .w64 a b => pure (1, a, b, 0)
    | .complement r => pure (2, r, r, 0)
    | .bswap r => pure (3, r, r, 0)
    | .exchange a b => pure (4, a, b, 0)
    | .lea a b disp => pure (5, a, b, disp.val)
    | _ => throw <| IO.userError "unsupported CUDA instruction"
  return s!"{opcode} {index src} {index dst} {disp}\n"

private def filter (input output : IO.FS.Handle) (windows : Array Discovery.Window) :
    IO (Array (List Nat)) := do
  let mut request := #[s!"{windows.size}\n"]
  for window in windows do
    request := request.push s!"{window.before.length} {window.pool.size} {window.limit}\n"
    for i in window.before do
      request := request.push (← encode window i)
    for i in window.pool do
      request := request.push (← encode window i)
  input.putStr (String.join request.toList)
  input.flush
  let mut result := #[]
  for window in windows do
    let line ← output.getLine
    let "M" :: ids := ((trim line).splitOn " ") | throw <| IO.userError "CUDA filter stopped"
    let candidates ← ids.mapM fun id => do
      let some index := id.toNat? | throw <| IO.userError "invalid CUDA result"
      unless index < window.candidateCount do
        throw <| IO.userError "CUDA filter returned an out-of-range candidate"
      return index
    result := result.push candidates.mergeSort
  return result

def withFilter (action : (Array Discovery.Window → IO (Array (List Nat))) → IO UInt32) :
    IO UInt32 := do
  let app ← IO.appPath
  let dir := app.parent.getD "."
  let helper := dir / "asmr-opt-gpu"
  let child ← IO.Process.spawn {
    cmd := helper.toString, stdin := .piped, stdout := .piped, stderr := .inherit }
  try
    let ready ← child.stdout.getLine
    unless ready.startsWith "READY " do
      throw <| IO.userError "CUDA helper could not initialize"
    IO.eprintln s!"GPU filter: {trim (ready.drop 6).toString}"
    let result ← action (filter child.stdin child.stdout)
    child.stdin.putStr "0\n"
    child.stdin.flush
    let status ← child.wait
    unless status == 0 do throw <| IO.userError s!"CUDA helper exited with status {status}"
    return result
  catch error =>
    try child.kill catch _ => pure ()
    discard child.wait
    throw error

end Gpu
end AsmrOpt
