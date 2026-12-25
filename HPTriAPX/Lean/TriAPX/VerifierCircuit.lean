module
public import TriAPX.VerifierTest

/-! A fixed threshold index in a fixed request is enough for every
language in NP. Use the actual machine compiler on the verifier task. -/
@[expose] public section
namespace TriAPX.Decision.Verifier
open CubicHP.Machine CubicHP.BinarySource CubicHP.Ratios CubicHP.Amplify
variable {α : Type} {enc : α → Tape} {L : α → Prop} (V : Verifier enc L)
  (H : Hardware V.task) (x : α)

noncomputable section

def fixed : Factor := ⟨2,by decide⟩
def index : Fin (CubicHP.Machine.levels V.algorithm fixed) :=
  ⟨1,by
    change 1 < 2 * precision 2 fixed + 1
    have h : 0 < precision 2 fixed := Nat.succ_pos _
    omega⟩

def circuit := H.family V.algorithm fixed (V.input x) V.index
def problem := (V.circuit H x).compile.problem

theorem equivalent : L x ↔ (V.problem H x).Sat := by
  let v := precision V.algorithm.B fixed
  have p : 0 < v := Nat.succ_pos _
  rw [V.threshold x v p]
  have ok := (H.compiler V.algorithm).exact fixed (V.input x)
  constructor
  · exact fun b => satisfiable _ _ (bounded V.algorithm (V.input x)) ok V.index b
  intro sat
  obtain ⟨z,h⟩ := (Source.Decision.equivalent (V.circuit H x)).mpr sat
  exact ⟨_,(ok V.index z).symm.trans h⟩

def target := Source.Ternary.word (V.problem H x)

open Source.Ternary

theorem separation : Isolated (V.target H x) ∧ 0 < ceiling (V.target H x) ∧
    (L x → optimum (V.target H x) = ceiling (V.target H x)) ∧
    (¬L x → gap.K * optimum (V.target H x) ≤ (gap.K - 1) * ceiling (V.target H x)) := by
  obtain ⟨_,iso,pos,yes,no⟩ := Source.Ternary.separation (V.problem H x)
  exact ⟨iso,pos,fun h => yes ((V.equivalent H x).mp h),
    fun h => (no (mt (V.equivalent H x).mpr h)).2.2⟩

theorem decide (f : Fold (V.target H x)) (near : Approx f 1 gap.K) :
    highScore f gap.K ↔ L x :=
  (decideSat _ f near).trans (V.equivalent H x).symm

end
end TriAPX.Decision.Verifier
