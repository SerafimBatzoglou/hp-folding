module
public import TriAPX.PacketTime

/-! A polynomial-time, fixed-gap hardness theorem for explicitly
encoded sorted formulas with three distinct variables per clause. -/
@[expose] public section
namespace TriAPX.Decision
open NPComplete.CookLevin CubicHP.Machine CubicHP.Machine.Stack Source.Ternary

structure Input where
  v : ℕ
  n : ℕ
  F : Formula v n
  live : 0 < n
  sorted : F.Sorted
  bounded : F.Bounded gap.d

namespace Input
variable (I : Input)
def tape := Program.formula I.F
def yes := ∃ a, failures I.F a = ∅
def no := I.F.Far gap.g
def word := gap.word I.F I.live I.sorted

theorem disjoint (a : I.yes) (b : I.no) : False := by
  obtain ⟨z,h⟩ := a
  have g := b z
  rw [h,Finset.card_empty,Nat.mul_zero] at g
  exact I.live.not_ge g

end Input

variable {α : Type} {enc : α → Tape} {L : α → Prop}

namespace Verifier
variable (V : Verifier enc L) (H : Hardware V.task)

noncomputable def output (x : α) : Input where
  v := Source.Rows.vars (V.expanded H x)
  n := Source.Rows.count (V.expanded H x)
  F := clauses (V.problem H x)
  live := Source.Ternary.live (V.problem H x)
  sorted := order (V.problem H x)
  bounded := degree (V.problem H x)

theorem write : Poly enc Input.tape (V.output H) :=
  Fast.poly fixed (Source.Packet.write (V.signed H))

theorem gap_output (x : α) :
    (L x → (V.output H x).yes) ∧ (¬ L x → (V.output H x).no) :=
  ⟨fun h => Source.Ternary.complete (V.problem H x) ((V.equivalent H x).mp h),
    fun h => far (V.problem H x) (mt (V.equivalent H x).mpr h)⟩

end Verifier

theorem sortedHard (h : InNP enc L) :
    ∃ f : α → Input, Poly enc Input.tape f ∧
      ∀ x, (L x ↔ (f x).yes) ∧ (¬L x ↔ (f x).no) := by
  obtain ⟨V⟩ := verifier h
  obtain ⟨H⟩ := hardware V.algorithm
  refine ⟨V.output H,V.write H,fun x => ?_⟩
  obtain ⟨a,b⟩ := V.gap_output H x
  refine ⟨⟨a,fun u => ?_⟩,⟨b,fun u w => Input.disjoint _ (a w) u⟩⟩
  exact of_not_not fun w => Input.disjoint _ u (b w)

end TriAPX.Decision
