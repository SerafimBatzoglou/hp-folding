module

public import SquareFold.Subselection

/-! The ordinary product on just the centers is sufficient when
the two unit counts agree. It also gives an explicit test for
unequal counts where no additional alignment proof is needed. -/
@[expose] public section
namespace SquareFold.Units
open SquareHP

variable {w : Word} {A B : Finset (Idx w)} {v : ℤ}

def directedCost (A B : Finset (Idx w)) (v : ℤ) :=
  Middle.v B.card (2*v+1) (units B) (units A)

def allowance (A B : Finset (Idx w)) :=
  min ((edges A B).card:ℤ) (B.card:ℤ)

def residual (A B : Finset (Idx w)) (v : ℤ) :=
  ((units A:ℤ)-units B)*(B.card+2*(units B:ℤ)-(2*v+1)) -
    (units B:ℤ)*(2*(units B:ℤ)-B.card)

theorem center_estimate (d : Disjoint A B) {rev : Bool}
    (h : runPrice rev (centers A) B v false) :
    directedCost A B v ≤ 2*allowance A B + residual A B v := by
  have k := Sites.nonnegative (d.mono_left (center_sub A)) h
  rw [K,centers_single,center_card] at k
  have p : ((edges (centers A) B).card : ℤ) ≤ allowance A B := by
    simpa only [allowance,Nat.cast_min] using Int.ofNat_le.mpr (center_edges A B)
  unfold directedCost Middle.v residual
  linarith only [k,p]

theorem center_equal (d : Disjoint A B) {rev : Bool}
    (h : runPrice rev (centers A) B v false) (e : units A = units B) :
    directedCost A B v ≤ 2*allowance A B := by
  have low : (B.card:ℤ) ≤ 2*(units B:ℤ) := by exact_mod_cast (limits B).1
  have a : residual A B v ≤ 0 := by
    unfold residual
    rw [e,sub_self,zero_mul,zero_sub]
    exact neg_nonpos.mpr (mul_nonneg (by positivity) (sub_nonneg.mpr low))
  have := center_estimate d h
  omega

theorem center_fold (w : Word) (c : ℕ) :
    ∃ f : Fold w, let r := arms w c
                  directedCost r.1 r.2 (score c f) ≤ 2*allowance r.1 r.2 +
                    residual r.1 r.2 (score c f) ∧
                  (units r.1 = units r.2 → directedCost r.1 r.2 (score c f) ≤
                    2*allowance r.1 r.2) := by
  obtain ⟨f,h⟩ := Sites.subset_witness (w := w) (c := c) false
    (center_sub (arms w c).1) (Finset.Subset.refl _)
  exact ⟨f,center_estimate (arms_disjoint w c) (h false),
    center_equal (arms_disjoint w c) (h false)⟩

end SquareFold.Units
