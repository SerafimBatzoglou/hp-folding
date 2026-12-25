module
public import TriAPX.BinaryMaps

/-! Mathematical correctness on ordinary binary inputs and outputs,
with total solution conversion even on malformed direction strings. -/
@[expose] public section
namespace TriAPX.Binary
open CubicHP.Machine CubicHP.BinarySource CubicHP.Ratios
variable {T : Task} (A : T.Approximation) (H : Hardware T)

def convert (r : Factor) (x : T.Input) (y : Candidate) : Candidate :=
  match decode (Transfer.word A H r x) y with
  | none => A.seed x
  | some f => Transfer.read A H r x f

def reduction : Maps T where
  ratio := Transfer.ratio A
  target r x := bits (Transfer.word A H r x)
  solution := convert A H

theorem valid (r : Factor) (x : T.Input) (y : Candidate) :
    T.feasible x.val (convert A H r x y) = true := by
  unfold convert
  split
  · exact (A.good x).1
  exact Transfer.feasible A H r x _

theorem correct : (reduction A H).Correct := by
  refine ⟨fun r x y _ => valid A H r x y,?_⟩
  intro r x y near
  simp only [reduction,hp,word_bits] at near
  obtain ⟨f,e⟩ := decoded near.1
  have eq : (reduction A H).solution r x y = Transfer.read A H r x f := by
    simp only [reduction,convert,e]
  rw [eq]
  exact Transfer.recovered A H r x f ((performance _ e).mp near)

include A in
theorem mathematical :
    ∃ F : Maps T, F.Correct ∧ Computes request request F.ratio ∧
      Computes request request F.ratio.symm ∧
      ∀ r x, Isolated (word (F.target r x)) ∧ 0 < ceiling (word (F.target r x)) ∧
        ∀ y, T.feasible x.val (F.solution r x y) = true := by
  obtain ⟨D⟩ := hardware A
  refine ⟨reduction A D,correct A D,(Transfer.machines A).1,(Transfer.machines A).2,?_⟩
  intro r x
  simp only [reduction,word_bits]
  exact ⟨(Transfer.shape A D r x).1,(Transfer.shape A D r x).2,valid A D r x⟩

end TriAPX.Binary
