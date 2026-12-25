module
public import TriAPX.MachineRatio

/-! For each machine task in APX, one word and one deterministic
solution map for every ratio and instance. The remaining effectiveness
obligations concern word generation and decoding. -/
@[expose] public section
namespace TriAPX.Transfer
open CubicHP.Machine CubicHP.Ratios CubicHP.BinarySource Source.Family

variable {T : Task} (A : T.Approximation) (H : Hardware T) (r : Factor) (x : T.Input)

theorem positive : 0 < CubicHP.Machine.levels A r := Nat.succ_pos _

def word := Source.Family.target (positive A r) (H.family A r x)
def read (f : Fold (word A H r x)) :=
  Source.Family.solution (positive A r) (H.family A r x) (source A x) f

theorem shape : Isolated (word A H r x) ∧ 0 < ceiling (word A H r x) :=
  let b := Source.Ternary.gap.batchShape (batch (positive A r) (H.family A r x))
  ⟨b.1,b.2.1⟩

theorem seed (f : Fold (word A H r x)) :
    (source A x).ratio A.B 1 (read A H r x f) :=
  baseline (source A x) (choices (positive A r) (H.family A r x) f) (A.good x)

theorem feasible (f : Fold (word A H r x)) :
    T.feasible x.val (read A H r x f) = true := (seed A H r x f).1

theorem recovered (f : Fold (word A H r x)) (good : close (ratio A r) f) :
    meets (source A x) r (read A H r x f) := by
  apply relax A r f _ x (seed A H r x f) good
  exact conversion (positive A r) (H.family A r x) (source A x)
    (bounded A x) ((H.compiler A).exact r x) (A.good x) (Nat.succ_pos _)
    (Nat.lt_succ_self _) le_rfl f

theorem transfer :
    ∃ (g : Factor ≃o Factor) (w : Factor → T.Input → Word)
      (s : ∀ y i, Fold (w y i) → Candidate),
      Computes request request g ∧ Computes request request g.symm ∧
      ∀ y i, (Isolated (w y i) ∧ 0 < ceiling (w y i)) ∧
        ∀ f, T.feasible i.val (s y i f) = true ∧
          (close (g y) f → meets (source A i) y (s y i f)) := by
  obtain ⟨D⟩ := hardware A
  exact ⟨ratio A,word A D,read A D,(machines A).1,(machines A).2,
    fun y i => ⟨shape A D y i,fun f => ⟨feasible A D y i f,recovered A D y i f⟩⟩⟩

end TriAPX.Transfer
