module

public import SquareHP.VisitAllowance

/-! Select both adjustment paths for an actual visit. A cover uses
    its own label and hence has zero change in duration. -/
@[expose] public section
namespace SquareHP.Rails.Instance.Assignment
open Draw
variable {A : Instance} (P : A.Assignment) {i : ℕ}

theorem cover_payment (m : i ∈ A.stock.C) (r : ℕ) :
    A.payment i (P.label i) r = A.s.J := by
  rw [P.cover_label m,payment,changeIn,sub_self,add_zero]

theorem bill_range (m : i ∈ A.objects) (r : ℕ) :
    A.payment i (P.label i) r%2 = 0 ∧ A.s.J ≤ 2*A.payment i (P.label i) r ∧
      A.payment i (P.label i) r ≤ 2*A.s.J := by
  obtain ⟨w,u⟩ := A.legal_J
  rcases Finset.mem_union.mp m with h|h
  · have := A.payment_range h (P.destination h) r
    change A.payment i (P.place i).2 r%2 = 0 ∧ A.s.J ≤ 2*A.payment i (P.place i).2 r ∧
      A.payment i (P.place i).2 r ≤ 2*A.s.J
    omega
  rw [P.cover_payment h]
  omega

theorem arrival_fan (m : i ∈ A.objects) {c : Costs} (h : A.Small c 8000) :
    ∃ n S, (P.visitBox i).firstFan n S ∧ ∀ r, r ≤ 4 →
      c r+((P.visitBox i).inCost r+n r) = A.s.J.toNat := by
  obtain ⟨n,f,g,e⟩ := A.adjust_plain (P.arrival_short m h)
  have a := g.fall (P.visitR i) (99*A.s.unitZ) (s := A.s)
  rw [show 99*A.s.unitZ-A.s.unitZ = 98*A.s.unitZ by omega] at a
  refine ⟨cost5 n,_,a,?_⟩
  intro r j
  have t := e (index5 r)
  simp only [index5_val j] at t
  unfold cost5
  omega

theorem entry_fan (m : i ∈ A.objects) :
    ∃ n T, (P.visitBox i).secondFan n T ∧ ∀ r, r ≤ 4 →
      (P.visitBox i).approachCost r+n r = A.charge i (P.label i) r := by
  obtain ⟨n,f,g,e⟩ := A.s.adjust (P.entry_short m) (fun r => A.payment i (P.label i) r.val)
    (fun r => P.bill_range m r.val)
  have a := g.fall (P.visitR i) (94*A.s.unitZ) (s := A.s)
  rw [show 94*A.s.unitZ-A.s.unitZ = 93*A.s.unitZ by omega] at a
  refine ⟨cost5 n,_,a,?_⟩
  intro r j
  have t := e (index5 r)
  simp only [index5_val j] at t
  unfold cost5 charge
  omega

end SquareHP.Rails.Instance.Assignment
