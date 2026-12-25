import FccHP.CodedPacking

/-! Exercise the actual retain and emit functions on tiny instances.
The address fixture deliberately uses smaller parameters than Large. -/
open FccHP FccHP.Coding

private def toy : Rules 1 :=
  fun i a _ => xor (a.1 ⟨0,by
    have one : ∀ j, rate 1 j = 1 := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih => rw [rate,ih]; rfl
    simp [width,one]⟩) (a.2.val == i)

private def sym (i : Fin 6) := i.val/2
private def gen (x : ℕ × Fin 3) := (x.1*3 + x.2.val)%7

private def survivors (s : ℕ) (loc : Fin 6 → Site) : String :=
  let remaining := retain Finset.univ loc sym gen s
  String.join (((List.finRange 6).flatMap (fun i => (List.finRange 3).map
    (fun j => if (i,j) ∈ remaining then "1" else "0"))))

def main : IO Unit := do
  let digits := (List.finRange (packets 1 3)).map
    (fun j => if emit toy 3 (fun _ => false) j ⟨0,by decide⟩ then "1" else "0")
  IO.println (String.join digits)
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let data := (line.trimAscii.toString.splitOn " ").map String.toInt!
    let loc := fun i : Fin 6 =>
      (data[3*i.val+1]!,data[3*i.val+2]!,data[3*i.val+3]!)
    IO.println (survivors data[0]!.toNat loc)
