module

public import SquareFold.SoloTest

/-! Each X double carries at most two marks, and all remaining
marks are long first-only marks. Keep their matrix charge. -/
@[expose] public section
namespace SquareFold.Units.Bonus
open Middle

theorem solo_cover (s t : Finset ℤ) :
    (marks s t).card ≤ 2*(pairs s).card + (long s t).card := by
  have sub : marks s t ⊆ (pairs s ∪ (pairs s).image (fun z => z+2)) ∪ long s t := by
    intro x m
    by_cases a : x ∈ pairs s
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ a)
    by_cases b : x-2 ∈ pairs s
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨_,b,by omega⟩))
    exact Finset.mem_union_right _ (solo_sub (Finset.mem_filter.mpr ⟨m,b,a⟩))
  have := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have := Finset.card_union_le (pairs s) ((pairs s).image fun z => z+2)
  have := Finset.card_image_le (s := pairs s) (f := fun z => z+2)
  omega

theorem solo_price (s t : Finset ℤ) {q x : ℤ}
    (eq : q = (marks s t).card) (nx : x = (pairs s).card) (big : 7 ≤ q) :
    let p := matrix s t
    let l := p.A+p.n
    let r := p.B+p.m
    q ≤ 2*x+l ∧ soloFloor q x l r ≤ 8*(p.credit+supplement s t) := by
  subst q
  intro p l r
  let q : ℤ := (marks s t).card
  have low : q ≤ 2*x+p.A := by
    rw [nx]
    change ((marks s t).card:ℤ) ≤ 2*((pairs s).card:ℤ) + (long s t).card
    exact_mod_cast solo_cover s t
  have a : max 0 (q-2*x) ≤ p.A := max_le p.ha (by omega)
  have := p.hn
  refine ⟨by unfold l; unfold q at low; omega,?_⟩
  have := p.hf
  have := p.hg
  have := p.hc
  have := p.hd
  have := p.hi
  have := p.hj
  have nf : p.n ≤ p.f := Int.ofNat_le.mpr (long_le s t)
  have mg : p.m ≤ p.g := Int.ofNat_le.mpr (long_le t s)
  have := p.sizeX
  have := p.sizeY
  have dx : 0 ≤ firstCoeff q l r := by unfold firstCoeff l q; split <;> omega
  have dy : 0 ≤ 4*q-12-r := by unfold r q; omega
  have pos : 0 ≤ supplement s t := by unfold supplement spare; omega
  have e := mul_le_mul_of_nonneg_left a dx
  have b := mul_nonneg dy p.hb
  have z := le_max_left 0 (q-2*p.f-p.A-1)
  unfold soloFloor
  unfold q l r at *
  linarith only [e,b,z,p.residual,pos]

end SquareFold.Units.Bonus

namespace SquareFold.Middle
open Large

def WithSolo (W : ℤ) (reject : ChargeTest) : Prop :=
  ∀ {xs ys : List ℕ} {H M E F B q y l r G X k : ℤ},
    Parts xs H → Parts ys M → H ≤ M → 1 ≤ M →
    E ≤ (xs.sum:ℤ) → F ≤ (ys.sum:ℤ) →
    2*(runPairs xs ys:ℤ) + 2*xs.length*(ys.length:ℤ) ≤ B →
    G + 2*(runPairs xs ys:ℤ) - xs.length*(ys.length:ℤ) ≤ B →
    splitCost q X y k l r ≤ 8*G →
    (∃ f, 0 ≤ f ∧ 2*f ≤ q ∧ (2 ≤ r → curveCost q X y k l r f ≤ 8*G)) →
    Parts ys (blockCap W (E+q+r-X) (F+q+l) X k M) →
    (q ≤ 2*X+l ∧ soloFloor q X l r ≤ 8*G) →
    reject q X y k B H M l r E F = false

theorem WithBlock.solo {W : ℤ} {reject : ChargeTest} (ok : WithBlock W reject) :
    WithSolo W reject := by
  intro xs ys H M E F B q y l r G X k x t ord pos e f ordinary posted charge counts cap _
  exact ok x t ord pos e f ordinary posted charge counts cap

theorem solo_equal (B H M Y E F C : ℤ) :
    soloFail B H M Y E F C = blockFail B H M Y E F C := by
  unfold soloFail blockFail
  rw [Bool.or_comm]

theorem solo_sound (W : ℤ) : WithSolo W (soloReject W) := by
  intro xs ys H M E F B q y l r G X k x t ord pos e f ordinary posted charge counts cap extra
  have prior := block_sound W x t ord pos e f ordinary posted charge counts cap
  have b := block_budget x t ord pos e f ordinary posted cap extra.2
  have h := decide_eq_false (not_lt.mpr extra.1)
  simp only [soloReject,solo_equal,h,b,Bool.false_or,Bool.or_false]
  exact prior

end SquareFold.Middle
