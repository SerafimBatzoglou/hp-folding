module

public import SquareHP.SpliceToken

/-! Realize a whole changed portion on the original five clocks and
    identify the interior exceptions with the score certificate. -/
@[expose] public section
namespace SquareHP.Rails.Instance
open Draw
variable (A : Instance) {i k : ℕ} {x : ℕ → Site} {S : Regions}

structure Approach (i k : ℕ) (x : ℕ → Site) (S : Regions) : Prop where
  lane : ∀ r, r ≤ 4 → Run (x r) (A.tokenTable i k r (A.first i)) (A.charge i k r+1) (S r)
  exclusive : ∀ r, r ≤ 4 → ∀ t, t ≤ 4 → ∀ p, S r p → S t p → r = t
  meet : ∀ r, r ≤ 4 → ∀ t, t ≤ 4 → ∀ p, S r p → A.tokenSpace i k t p →
    r = t ∧ p = A.tokenTable i k r (A.first i)

def combinedSpace (i k : ℕ) (S : Regions) : Regions :=
  fun r p => S r p ∨ A.tokenSpace i k r p

theorem splice_five (h : i ∈ A.stock.T) (l : k ∈ A.stock.T) (g : A.Approach i k x S) :
    ∃ v, Ribbon (A.plan.timer 10) v (A.lead i) (A.last i) (A.combinedSpace i k S) ∧
      ∀ r, r ≤ 4 → v r (A.lead i) = x r ∧
        v r (A.last i) = A.tokenTable i k r (A.last i) ∧
        (i = k → ∀ a, A.first i ≤ a → a ≤ A.last i → v r a = A.tokenTable i k r a) := by
  have each (r) (u : r ≤ 4) := A.splice_lane h l u (g.lane r u)
    (fun p a b => (g.meet r u r u p a b).2)
  choose! v e q using each
  refine ⟨v,⟨e,?_⟩,q⟩
  intro r a t b p u w
  rcases u with u|u <;> rcases w with w|w
  · exact g.exclusive r a t b p u w
  · exact (g.meet r a t b p u w).1
  · exact (g.meet t b r a p w u).1.symm
  exact (A.rendered i l).exclusive r a t b p u w

namespace Assignment
variable {A} (P : A.Assignment)

theorem token_spelling (h : i ∈ A.stock.T) (g : A.Approach i (P.place i).2 x S) :
    ∃ v, Ribbon (A.plan.timer 10) v (A.lead i) (A.last i)
        (A.combinedSpace i (P.place i).2 S) ∧
      ∀ r, r ≤ 4 → v r (A.lead i) = x r ∧
        v r (A.last i) = A.tokenTable i (P.place i).2 r (A.last i) ∧
        ∀ a, A.first i ≤ a → a ≤ A.last i → a ∉ P.sacrificed →
          v r a = A.tokenTable i (P.place i).2 r a := by
  obtain ⟨v,b,f⟩ := A.splice_five h (P.destination h) g
  refine ⟨v,b,fun r u => ⟨(f r u).1,(f r u).2.1,?_⟩⟩
  intro a lo hi good
  apply (f r u).2.2 _ a lo hi
  by_contra w
  apply good
  exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_filter.mpr ⟨h,Ne.symm w⟩,Finset.mem_Icc.mpr ⟨lo,hi⟩⟩

end Assignment
end SquareHP.Rails.Instance
