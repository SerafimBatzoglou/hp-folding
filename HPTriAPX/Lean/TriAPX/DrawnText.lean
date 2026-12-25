module
public import TriAPX.RouteVisits

/-! Exact strip traces with the pair indexing and the positions of
the letter constructor, for every complete frame or sliding unit. -/
@[expose] public section
namespace TriAPX.Slots.Outer
open Finset
variable {k : ℕ} {T l r : ℤ} (A : Outer k T) (p : 0 ≤ l) (q : 0 ≤ r)

theorem time_size : ((A.text p q).s : ℤ) = (A.draw p q).len :=
  Int.toNat_of_nonneg (A.draw p q).nonneg

def traces : (A.text p q).Traces (A.draw p q) univ where
  length := A.time_size p q
  place a z := z + A.rack.place a + A.base
  unique _ _ _ _ eq := add_right_cancel (add_right_cancel eq)
  step _ _ _ _ h := by rwa [Adj,add_sub_add_right_eq_sub,add_sub_add_right_eq_sub]
  rev a _ := Mount.small k a
  first _ _ _ := Nat.le_add_left 1 _
  last a _ t := by
    have h := A.tick_bounds p q (a,t)
    have e := A.position p q (a,t)
    have y := A.time_size p q
    change _ + 4*A.rack.markSize a + 7 ≤ _
    change _ ∧ A.tick p (a,t) + Strip.steps (A.rack.markSize a) < _ at h
    unfold Strip.steps at h
    omega
  trace a _ t i u v := by
    obtain ⟨j,shift,back,num⟩ := A.rack.index_data (a,t)
    have b : i ≤ Strip.steps (A.rack.unit (index (a,t)) (index (a,t)).isLt).j := by
      rw [j]; exact v
    have g := A.draw_trace p q _ u b
    rw [j,shift,back,num] at g
    rw [A.position p q,add_sub_cancel_right]
    exact g

def slide_traces : A.slideText.Traces A.slide univ := A.traces _ _

theorem slide_paired : A.slideText.Paired := fun _ => rfl

def displaced (B : Outer k T) (same : A.rack = B.rack) (radius : A.S.R = B.S.R) :
    A.slideText.Traces B.slide univ := by
  rw [A.slide_same B same radius]
  exact B.slide_traces

end TriAPX.Slots.Outer
