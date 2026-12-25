import CubicHP.LayoutWindow

/-! An eight-state TM0 simulation, including moves in both directions, erasure,
    halting and blank reads outside the supplied input. -/
open Turing NPComplete.CookLevin CubicHP.Sim CubicHP.Clause

private def transition (q : Fin 8) (s : Option Bool) :
    Option (Fin 8 × TM0.Stmt (Option Bool)) :=
  match q.val with
  | 0 => some (if s.getD false then 2 else 1,.move .right)
  | 1 => some (if s.getD false then 4 else 3,.write none)
  | 2 => some (if s.getD false then 3 else 4,.write none)
  | 3 => some (5,.move .left)
  | 4 => some (6,.move .left)
  | 5 => some (7,.write (some false))
  | 6 => some (7,.write (some true))
  | _ => none

private def computer : Computer where
  Λ := Fin 8
  M := transition
  S := Finset.univ
  supports := ⟨Finset.mem_univ _,fun {_ _ _ _} _ _ => Finset.mem_univ _⟩
private def E : Enumeration computer :=
  ⟨List.ofFn (fun k : Fin 8 => (⟨k,Finset.mem_univ (α := Fin 8) k⟩ : ↥computer.S)),
    fun q => List.mem_ofFn.mpr ⟨q.val,Subtype.ext rfl⟩⟩

private def inputs : List (Pattern 2) :=
  [[],[.inr 1],[.inr 0,.inr 1],[.inr 1,.inr 0],[.inr 0,.inr 0],
   [.inl true,.inr 0],[.inr 1,.inl false]]

private def emit : {n : ℕ} → CubicHP.Amplify.Circuit n → IO Unit
  | _,.out i => IO.println s!"O {i.val}"
  | _,.gate g c => do
    IO.println s!"G {g.left.val} {g.right.val} {(g.op 0 0).val}{(g.op 0 1).val}{(g.op 1 0).val}{(g.op 1 1).val}"
    emit c

private def emitFlat (b : CubicHP.Wires.Layout.Block) : IO Unit := do
  for g in b.rows do
    IO.println s!"F {g.left} {g.right} {(g.op 0 0).val}{(g.op 0 1).val}{(g.op 1 0).val}{(g.op 1 1).val}"
  IO.println s!"R {b.out}"

def main (args : List String) : IO Unit := do
  for p in inputs do
    for t in [:7] do
      let C := E.decision 0 p t
      IO.println s!"T {t}"
      emit C
      if args == ["layout"] then
        emitFlat (CubicHP.Wires.Layout.device E 0 p (.inr (head 0,some true)) t 2 CubicHP.Wires.Layout.slot)
      (← IO.getStdout).flush
