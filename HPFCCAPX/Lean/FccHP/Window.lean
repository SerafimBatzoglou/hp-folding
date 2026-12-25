module

public import FccHP.Congestion

/-! An alternating path can leave a row interval only through its two
cuts. On each cut it must visit one specified site per axial index. -/
@[expose] public section
namespace FccHP.Fold
variable {w : Word} {f : Fold w} {N k : ℕ}

def Alternating (f : Fold w) (k : ℕ) (p : ℕ → Site) :=
  ∀ i, i+1 < k → p (i+1) ∈ f.opps (p i)

namespace Panel
variable (a : f.Panel N) {l u r s z j : ℤ} {p : ℕ → Site}

def window (I J : Finset ℤ) :=
  ((I ×ˢ J).image fun t => a.base t.1 t.2) ∪ ((I ×ˢ J).image fun t => a.outer t.1 t.2)

def gates (l u : ℤ) (J : Finset ℤ) := J.image (a.down l) ∪ J.image (a.up u)

theorem window_card (I J : Finset ℤ) : (a.window I J).card ≤ 2*(I.card*J.card) := by
  rw [two_mul,← Finset.card_product]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)

theorem gates_card (l u : ℤ) (J : Finset ℤ) : (a.gates l u J).card ≤ 2*J.card := by
  rw [two_mul]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)

theorem window_mem {I J : Finset ℤ} {y : Site} (hz : z ∈ I) (hj : j ∈ J)
    (e : a.Pair z j y) : y ∈ a.window I J := by
  have m := Finset.mem_product.mpr (show (z,j).1 ∈ I ∧ (z,j).2 ∈ J from ⟨hz,hj⟩)
  rcases e with h|h
  · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_,m,h.symm⟩)
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,m,h.symm⟩)

theorem uses (h : f.Alternating k p) (b : a.Pair z j (p 0))
    (row : l ≤ z ∧ z ≤ u) (col : r ≤ j ∧ j ≤ s)
    (margin : -(N : ℤ) < l ∧ u < N) (pad : -(N : ℤ) < r-k ∧ s+k < N) :
    Uses p k (a.window (Finset.Icc l u) (Finset.Icc (r-k) (s+k)))
      (a.gates l u (Finset.Icc (r-k) (s+k))) := by
  apply or_iff_not_imp_right.mpr
  intro no
  have walk (i : ℕ) (m : i < k) :
      ∃ t v : ℤ, l ≤ t ∧ t ≤ u ∧ r-i ≤ v ∧ v ≤ s+i ∧ a.Pair t v (p i) := by
    induction i with
    | zero => exact ⟨z,j,row.1,row.2,by omega,by omega,b⟩
    | succ i ih =>
      obtain ⟨t,v,it,ti,iv,vi,e⟩ := ih (by omega)
      have mv : v ∈ Finset.Icc (r-k) (s+k) := Finset.mem_Icc.mpr (by omega)
      have free : p i ∉ a.gates l u (Finset.Icc (r-k) (s+k)) :=
        fun g => no ⟨i,by omega,g⟩
      rcases a.step (z := t) (j := v) (by omega) (by omega) e (h i m) with q|⟨q,g⟩|⟨q,g⟩
      · exact ⟨t,v,it,ti,by omega,by omega,q⟩
      · have lt : t < u := by
          by_contra! r'
          have eq : t = u := by omega
          rw [eq] at q
          exact free (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v,mv,q.symm⟩))
        rcases g with g|g
        · exact ⟨t+1,v,by omega,by omega,by omega,by omega,g.symm ▸ a.down_pair _ _⟩
        · exact ⟨t+1,v-1,by omega,by omega,by omega,by omega,g.symm ▸ a.down_pair _ _⟩
      · have gt : l < t := by
          by_contra! r'
          have eq : t = l := by omega
          rw [eq] at q
          exact free (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v,mv,q.symm⟩))
        rcases g with g|g
        · exact ⟨t-1,v,by omega,by omega,by omega,by omega,g.symm ▸ a.up_pair _ _⟩
        · exact ⟨t-1,v+1,by omega,by omega,by omega,by omega,g.symm ▸ a.up_pair _ _⟩
  intro i m
  obtain ⟨t,v,it,ti,iv,vi,e⟩ := walk i m
  exact a.window_mem (Finset.mem_Icc.mpr ⟨it,ti⟩) (Finset.mem_Icc.mpr (by omega)) e

end Panel
end FccHP.Fold
