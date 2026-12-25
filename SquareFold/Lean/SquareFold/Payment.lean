module

public import SquareFold.Close
public import SquareFold.Selection

/-! Transfer geometric contacts on a padded loop to the exact score.
We require original H indices and exclude the two backbone directions.
The order in the loop may be different from the order in the word. -/
@[expose] public section
namespace SquareFold.Rung
open SquareHP

variable {w : Word} {n s : ℤ}

def ordered (f : Fold w) (t : Finset (Idx w)) :=
  (t ×ˢ t).filter fun ij => ij.1.val+1 < ij.2.val ∧ Adj (f.pos ij.1) (f.pos ij.2)

theorem count_ordered (f : Fold w) (t : Finset (Idx w)) :
    (ordered f t).card = paid f t := by
  have count (u : Finset (Idx w × Idx w)) : u.card = ∑ _ ∈ u, (1:ℕ) := by simp
  rw [count,ordered, Finset.sum_filter,Finset.sum_product,paid]
  apply Finset.sum_congr rfl
  intro i _
  simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_one]

def times (n s : ℤ) (ij : Idx w × Idx w) :=
  let u := tick n s ij.1.val
  let v := tick n s ij.2.val
  (min u v, max u v)

/-- The turn of the cut never makes two consecutive original sites
eligible. Even when they straddle the cut one gap would be one. -/
theorem separated_indices {i j : Idx w} {u v : ℤ}
    (hi : tick n s i.val = u) (hj : tick n s j.val = v)
    (inner : u+1 < v) (outer : v+1 < u+n) : i.val+1 < j.val ∨ j.val+1 < i.val := by
  unfold tick at hi hj
  split_ifs at hi hj <;> omega

def Present (t : Finset (Idx w)) (n s u : ℤ) := ∃ i ∈ t, tick n s i.val = u

namespace Loop
variable (p : Loop n)

def Claim (t : Finset (Idx w)) (s u v : ℤ) :=
  Present t n s u ∧ Present t n s v ∧ u+1 < v ∧ v+1 < u+n ∧ Adj (p.path u) (p.path v)

theorem paid_claims (t : Finset (Idx w)) (hn : (w.length:ℤ) ≤ n) (hs : 0 ≤ s) (hr : s < n)
    (S : Finset (ℤ × ℤ)) (h : ∀ z ∈ S, p.Claim t s z.1 z.2) :
    S.card ≤ paid (p.restrict w hn hs hr) t := by
  let f := p.restrict w hn hs hr
  have sub : S ⊆ (ordered f t).image (times n s) := by
    rintro ⟨u,v⟩ hmem
    obtain ⟨⟨i,hi,eu⟩,⟨j,hj,ev⟩,a,b,z⟩ := h _ hmem
    change tick n s i.val = u at eu
    change tick n s j.val = v at ev
    change u+1 < v at a
    have ad : Adj (f.pos i) (f.pos j) := by
      change Adj (p.path (tick n s i.val)) (p.path (tick n s j.val))
      rw [eu,ev]
      exact z
    rcases separated_indices eu ev a b with l|l
    · refine Finset.mem_image.mpr ⟨(i,j),Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hi,hj⟩,l,ad⟩,?_⟩
      simp only [times,eu,ev,min_eq_left (show u ≤ v by omega),max_eq_right (show u ≤ v by omega)]
    · refine Finset.mem_image.mpr ⟨(j,i),Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hj,hi⟩,l,adj_symm ad⟩,?_⟩
      simp only [times,eu,ev,min_eq_right (show u ≤ v by omega),max_eq_left (show u ≤ v by omega)]
  rw [← count_ordered]
  exact (Finset.card_le_card sub).trans Finset.card_image_le

theorem score_claims (t : Finset (Idx w)) (sub : t ⊆ hs w)
    (hn : (w.length:ℤ) ≤ n) (hs : 0 ≤ s) (hr : s < n)
    (S : Finset (ℤ × ℤ)) (h : ∀ z ∈ S, p.Claim t s z.1 z.2) :
    S.card ≤ (p.restrict w hn hs hr).score :=
  (p.paid_claims t hn hs hr S h).trans (restore _ sub)

end Loop
end SquareFold.Rung
