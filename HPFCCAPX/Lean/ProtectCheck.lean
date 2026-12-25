import FccHP.ProtectVerify

/-! Compare the actual field choice, encoding, and two-solve decoder
to independently generated codewords and corruptions. -/
open FccHP.Protect

def digits {t : ℕ} (w : Bits t) :=
  String.join ((List.finRange t).map (fun i => if w i then "1" else "0"))

def parse (s : String) (t : ℕ) : Bits t :=
  let a := s.toList.toArray
  fun i => a[i.val]? == some '1'

def main : IO Unit := do
  let lines ← (← IO.getStdin).readToEnd
  for line in lines.splitOn "\n" do
    if line.isEmpty then continue
    let [w,r] := line.splitOn " " | throw (IO.userError "bad test")
    let t := w.length
    if r.length != length t then throw (IO.userError "wrong length")
    let x := parse w t
    let y := parse r (length t)
    let decoded := receiveArray t y
    IO.println s!"{prime t} {digits (send x)} {digits decoded.get}"
