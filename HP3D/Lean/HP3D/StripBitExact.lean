module

public import HP3D.StripStackTail

/-! A loop removing the lowest set bit counts exactly up to its fuel limit. Use this to certify upper bounds as well as lower bounds by masks. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


namespace Detour

theorem only_change (n i j : ℕ) (h : i<j)
    (a : (n+1).testBit i) (b : n.testBit i=false)
    (c : (n+1).testBit j) (d : n.testBit j=false) : False := by
  induction i generalizing n j with
  | zero =>
    cases j with
    | zero => omega
    | succ j =>
      rw [Nat.testBit_zero,decide_eq_false_iff_not] at b
      rw [Nat.testBit_succ,show (n+1)/2=n/2 by omega] at c
      rw [Nat.testBit_succ,c] at d
      contradiction
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [Nat.testBit_succ] at a b c d
      by_cases e : (n+1)/2=n/2
      · rw [e,b] at a
        contradiction
      rw [show (n+1)/2=n/2+1 by omega] at a c
      exact ih _ _ (by omega) a b c d

theorem one_drop (m : ℕ) : (support m).card ≤ (support (m &&& (m-1))).card + 1 := by
  cases m with
  | zero => simp [support]
  | succ n =>
    rw [Nat.succ_sub_one]
    let a := support (n+1)
    let b := support ((n+1) &&& n)
    have e (i : ℕ) (x : i ∈ a \ b) : (n+1).testBit i ∧ n.testBit i=false := by
      change i ∈ (support (n+1) \ support ((n+1) &&& n)) at x
      rw [Finset.mem_sdiff,in_support,in_support,Nat.testBit_and,Bool.and_eq_true] at x
      exact ⟨x.1,Bool.eq_false_iff.mpr (fun t => x.2 ⟨x.1,t⟩)⟩
    have f : (a \ b).card ≤ 1 := by
      apply card_le_one.mpr
      intro i t j u
      obtain ⟨p,q⟩ := e _ t
      obtain ⟨v,w⟩ := e _ u
      exact le_antisymm (le_of_not_gt fun h => only_change n j i h v w p q)
        (le_of_not_gt fun h => only_change n i j h p q v w)
    have s : b ⊆ a := by
      intro i h
      rw [show b=support ((n+1) &&& n) from rfl,in_support,Nat.testBit_and,Bool.and_eq_true] at h
      exact in_support.mpr h.1
    rw [card_sdiff_of_subset s] at f
    change a.card ≤ b.card + 1
    omega

theorem pop_limit (n m : ℕ) :
    countBits n m ≤ n ∧ (n ≤ countBits n m ∨ (support m).card ≤ countBits n m) := by
  induction n generalizing m with
  | zero => simp [countBits]
  | succ n ih =>
    rw [countBits]
    split
    next e => simp [e,support]
    have := one_drop m
    specialize ih (m &&& (m-1))
    omega

def included (a b : ℕ) := a &&& b == a

theorem included_bits {a b : ℕ} (h : included a b) {i : ℕ} (e : a.testBit i) :
    b.testBit i := by
  have f := congrArg (fun t : ℕ => t.testBit i) (eq_of_beq h)
  simpa [Nat.testBit_and,e] using f

theorem count_mono {a b : ℕ} (n : ℕ) (h : ∀ i, a.testBit i → b.testBit i) :
    countBits n a ≤ countBits n b := by
  have s : support a ⊆ support b :=
    fun i e => in_support.mpr (h i (in_support.mp e))
  rcases (pop_limit n b).2 with p|p
  · exact (pop_limit n a).1.trans p
  exact (count_bound n a).trans ((card_le_card s).trans p)

end Detour

end HP3D.Profile.Runs.Strip
