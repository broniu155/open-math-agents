import CoverCheck
import grid.All

/-! Streaming evaluation of the same Bool checkers used by the formal
certificates. This is an independent diagnostic, with no proof declarations. -/
open P723.Grid P723.Grid.Cert

def word32 (b : ByteArray) (p : Nat) : Nat :=
  (b.get! p).toNat + ((b.get! (p+1)).toNat <<< 8) +
  ((b.get! (p+2)).toNat <<< 16) + ((b.get! (p+3)).toNat <<< 24)

partial def readWords (b : ByteArray) (p n : Nat) : Nat :=
  if n = 0 then 0 else if n = 1 then word32 b p else
  let k := n / 2
  readWords b p k ||| (readWords b (p+4*k) (n-k) <<< (32*k))

def parseData (b : ByteArray) (offset : Nat) : IO (ProofData × Nat) := do
  let mut xs : Array Nat := #[]
  let mut p := offset
  for _ in [:15] do
    if p+4 > b.size then throw (.userError "Truncated field length")
    let len := 2 * word32 b p
    p := p+4
    if p+4*len > b.size then throw (.userError "Truncated field")
    xs := xs.push (readWords b p len)
    p := p+4*len
  return (⟨xs[0]!,xs[1]!,xs[2]!,⟨xs[3]!,xs[4]!,xs[5]!,xs[6]!,xs[7]!⟩,
    ⟨xs[8]!,xs[9]!,xs[10]!,xs[11]!,xs[12]!⟩,xs[13]!,xs[14]!⟩,p)

def main (args : List String) : IO Unit := do
  let start := ((args[0]?).bind String.toNat?).getD 0
  let stop := ((args[1]?).bind String.toNat?).getD 1087
  unless start < stop && stop ≤ 1087 do throw (.userError "Invalid interval")
  let mut frames := 0
  let mut columns := 0
  let mut total := 0
  for (g,j) in All.tables.zipIdx do
    if j < start then continue
    if j ≥ stop then break
    let file := ("0000" ++ toString j).takeEnd 4
    let bytes ← IO.FS.readBinFile s!"replay/{file}.bin"
    let mut offset := 0
    for s in List.finRange 4 do
      let (d, next) ← parseData bytes offset
      offset := next
      unless checkA g s d do throw (.userError s!"inner failure at frame {j} side {s}")
      unless checkB g s d do throw (.userError s!"outer failure at frame {j} side {s}")
      columns := columns + d.n
      total := total + (side g s).count
    unless offset = bytes.size do throw (.userError "Trailing data")
    frames := frames+1
    if frames % 25 = 0 then
      IO.println s!"Verified Bool results through frame {j}"
      (← IO.getStdout).flush
  unless frames = stop-start do throw (.userError "Frame count mismatch")
  IO.println s!"PASS [{start}, {stop}) frames={frames} sides={4*frames} columns={columns} families={total}"
