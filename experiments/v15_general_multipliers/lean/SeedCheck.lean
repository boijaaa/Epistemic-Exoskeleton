import WideData

/-- Check every expected index, including bases below the first lift. -/
def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "Expected one certificate file")
  let rows ← IO.FS.lines file
  let mut i := 0
  let mut starts := 0
  for m in [9:41] do
    for a in [m+1:Wide.first m + 2*m] do
      let some row := rows[i]? | throw (IO.userError "Missing certificate")
      unless Wide.test m a (Wide.parse row) do
        throw (IO.userError s!"Invalid certificate for base {a}, multiplier {m}")
      if Wide.first m ≤ a then starts := starts+1
      i := i+1
    IO.println s!"Checked through multiplier {m}, records {i}"
  unless rows.size = i && i = 2192 && starts = 1568 do
    throw (IO.userError "Wrong number of certificates")
  IO.println s!"PASS. {i} seeds, {starts} residue classes."
