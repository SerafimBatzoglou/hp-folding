import CubicHP

/-! Export all five variable equality patterns on three occurrences,
    all sign patterns, and an instance with longer cycles. -/
open CubicHP.Clause

private def emit {l : ℕ} (F : Formula l 3) : IO Unit := do
  IO.println s!"formula {l}"
  for c in List.finRange l do
    for k in List.finRange 3 do
      IO.println s!"literal {(F.var (c,k)).val} {(F.sign (c,k)).val}"
  let S := system (cycle F)
  for t in List.finRange (triples l) do
    IO.println s!"triple {(S t 0).val} {(S t 1).val} {(S t 2).val}"

private def patterns : List (Fin 3 → Fin 3) :=
  [![0,0,0], ![0,0,1], ![0,1,0], ![0,1,1], ![0,1,2]]

def main : IO Unit := do
  for f in patterns do
    for mask in List.range 8 do
      emit (l := 1) ⟨fun i => f i.2,fun i => if mask.testBit i.2.val then 1 else 0⟩
  for q in List.range 3 do
    emit (l := 4) ⟨fun i => ⟨(i.1.val * i.2.val+q)%3,by omega⟩,
      fun i => if (i.1.val+i.2.val+q)%2 = 0 then 1 else 0⟩
