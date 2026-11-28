import Derivatives

/-!
`derivtax`: read a scenario JSON on stdin, print the result JSON on stdout.

`derivtax --batch`: read one scenario JSON per line (JSON Lines) and write one compact result per
line, in order. A line that fails to parse or run yields `{"error": "..."}` on its line, so the
output always has exactly as many lines as the input (blank input lines are skipped).
-/

open Lean in
def runLine (line : String) : String :=
  match Derivatives.runJson line with
  | .ok j => j.compress
  | .error e => (Json.mkObj [("error", Json.str e)]).compress

def main (args : List String) : IO UInt32 := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  if args.contains "--batch" then
    repeat
      let line ← stdin.getLine
      if line.isEmpty then break
      let l := line.trimAscii.toString
      if l.isEmpty then continue
      stdout.putStrLn (runLine l)
      stdout.flush
    return 0
  let mut input := ""
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    input := input ++ line
  match Derivatives.runJson input with
  | .ok j => IO.println j.pretty; return 0
  | .error e => IO.eprintln s!"derivtax: {e}"; return 1
