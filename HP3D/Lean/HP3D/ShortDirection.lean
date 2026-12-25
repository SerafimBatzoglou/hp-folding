module

public import HP3D.ShortFront

/-! The direction is chosen before the shifts. A single decision covers all possible successes and all optional third columns. -/
@[expose] public section
namespace HP3D.Profile.Runs.Returns
open Finset Filter Topology
open scoped Classical


namespace Face
open Grid Lower FccHP

variable {p q : ℤ} {w : Gaps}

def Double (w : Gaps) := ∃ i, Inside w i ∧ Inside w (i+1)

theorem room_of_not_shallow (a : 0 ≤ p) (b : 0 ≤ q) (z : ¬Shallow w p q)
    {i : ℕ} (h : Inside w i) : 2-p < i ∧ (i:ℤ)+2-q < Lower.span w := by
  have d : ¬((p = 0 ∧ i = 2) ∨ (q = 0 ∧ i+2 = Lower.span w)) :=
    fun e => z ⟨i,h,e⟩
  have := h.1
  have := h.2.1
  omega

theorem first_inside {k : ℕ} (h : positives w = k+1) (u : 0 < k) :
    ∃ i, Inside w i ∧ i + 2*k ≤ Lower.span w := by
  obtain ⟨b,c,rfl,x⟩ := split_at w 1 (by omega)
  rw [positives_add] at h
  have := long_enough b
  have := long_enough c
  refine ⟨Lower.span b,⟨by omega,?_,at_cut ..⟩,?_⟩ <;> rw [span_append] <;> omega

theorem single_direction {k : ℕ} (h : positives w = k+1) (u : 0 < k)
    (a : 0 ≤ p ∧ p ≤ 2) (b : 0 ≤ q ∧ q ≤ 2) (z : ¬Shallow w p q) :
    ∃ plus, ∀ extra, Earn w p q plus extra (min k 2) := by
  obtain ⟨i,e,d⟩ := first_inside h u
  obtain ⟨l,r⟩ := room_of_not_shallow a.1 b.1 z e
  by_cases t : (i:ℤ)+1+2-q < Lower.span w
  · refine ⟨false,fun extra => ?_⟩
    have c := back_heads a b (w:=w) i l t
    exact (c.first e (short_counts extra).1.ge).mono (min_le_right ..)
  have s : min k 2 ≤ 1 := by omega
  by_cases v : 2-p < ((i-1:ℕ):ℤ)
  · refine ⟨false,fun extra => ?_⟩
    have y := e.1
    have c := back_heads a b (w:=w) (i-1) v (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at c
    exact (c.second e (short_counts extra).2.1).mono s
  exact ⟨true,fun extra => (tight e (p:=p) (q:=q) (by omega) (by omega) extra).mono s⟩

theorem direction {k : ℕ} (h : positives w = k+1) (u : 0 < k)
    (a : 0 ≤ p ∧ p ≤ 2) (b : 0 ≤ q ∧ q ≤ 2) (d : p-1 ≤ q ∧ q ≤ p+1)
    (hh : Bool) (correct : hh = true ↔ Double w) :
    ∃ plus : Bool, ∀ i j : Side, Earn w p q plus (if plus then j.2 else i.2)
      (Route.quote k hh i j (if plus then .positive else .negative)) := by
  by_cases z : Shallow w p q
  · refine ⟨true,fun i j => (shallow a b d z j.2).mono ?_⟩
    simp only [ite_true,Route.quote]
    split <;> omega
  cases hh
  · obtain ⟨f,e⟩ := single_direction h u a b z
    refine ⟨f,?_⟩
    cases f <;> intro i j <;> simp [Route.quote] <;> exact e _
  obtain ⟨m,r,s⟩ := correct.mp rfl
  have l := (room_of_not_shallow a.1 b.1 z r).1
  have y := (room_of_not_shallow a.1 b.1 z s).2
  refine ⟨false,fun i j => ?_⟩
  simpa [Route.quote] using hh_back a b l (by omega) r s i.2

end Face

end HP3D.Profile.Runs.Returns
