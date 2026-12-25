module

public import SquareFold.SiteBisect

/-! All Y sites of one bin induce the same cut order on X sites,
even when the new cut v lands inside a unit. -/
@[expose] public section
namespace SquareFold.Units.Arc
variable {s t R : Finset ℤ} {u p v x y : ℤ}

theorem one_crossing (h : EvenSpace s) (i : v ∈ s)
    (clear : ∀ x ∈ s, p ≠ x ∧ p ≠ x+1 ∧ p+1 ≠ x) :
    (pairs s).card ≤ (pairs (priorSites s p v)).card + (pairs (restSites s p v)).card + 1 := by
  have cov : pairs s ⊆ intact s (priorSites s p v) ∪ intact s (restSites s p v) ∪
      crossing s (v-1) := by
    intro x m
    have := clear x (start m)
    have := clear (x+2) (finish m)
    have := h x (start m) v i
    simp only [intact,priorSites,restSites,crossing,Finset.mem_union,Finset.mem_filter,
      m,start m,finish m,true_and]
    unfold lt
    omega
  have := (Finset.card_le_card cov).trans (Finset.card_union_le _ _)
  have := Finset.card_union_le (intact s (priorSites s p v)) (intact s (restSites s p v))
  have := intact_bound s (priorSites s p v)
  have := intact_bound s (restSites s p v)
  have := crossing_bound h (v-1)
  omega

theorem Gap.same_cut (g : Gap s R u) (h : EvenSpace s) (a : v ∈ s)
    (m : p ∈ R) (k : x ∈ s) (n : y ∈ R) :
    lt v x y ↔ ¬ lt p x v := by
  have head := rep_mem a
  have one := g.read h head m k
  have two := g.read h head n k
  have eq := one.trans two.symm
  have := g.space p m x k
  have := g.space y n x k
  have := g.space p m v a
  have := g.space y n v a
  have := g.space p m _ (head_mem head)
  have := g.space y n _ (head_mem head)
  have := h _ (head_mem head) _ k
  have cases := (rep_eq head).mp rfl
  clear one two
  unfold lt at *
  omega

theorem Gap.rest_safe (g : Gap s R u) (h : EvenSpace s)
    (a : v ∈ s) (m : p ∈ R) (b : y ∈ R) (t : Finset ℤ) :
    Safe (restSites s p v) (back t v y) := by
  have ord (x : ℤ) (i : x ∈ restSites s p v) : lt v x y :=
    (g.same_cut h a m (Finset.mem_filter.mp i).1 b).mpr (Finset.mem_filter.mp i).2
  constructor
  · refine ⟨y,?_⟩
    intro x i z j
    have := ord x i
    have := (Finset.mem_filter.mp j).2.1
    unfold lt at *
    omega
  intro x i z j
  have := ord x i
  have := (Finset.mem_filter.mp j).2
  have := (g.space _ b _ (Finset.mem_filter.mp i).1).2
  unfold lt at *
  omega

theorem Gap.prior_safe (g : Gap s R u) (h : EvenSpace s)
    (a : v ∈ s) (m : p ∈ R) (b : y ∈ R) (n : v ∉ t) :
    Safe (priorSites s p v) (front t v y) := by
  have ord (x : ℤ) (i : x ∈ priorSites s p v) : lt v y x := by
    obtain ⟨q,r⟩ := Finset.mem_filter.mp i
    exact (flip (g.space _ b _ q).1.symm).mp fun e => (g.same_cut h a m q b).mp e r
  constructor
  · refine ⟨v,?_⟩
    intro x i z j
    have := ord x i
    have := (Finset.mem_filter.mp j).2
    unfold lt at *
    omega
  intro x i z j
  have c : z ≠ v := fun e => n (e ▸ (Finset.mem_filter.mp j).1)
  have := ord x i
  have := (Finset.mem_filter.mp j).2
  have := (g.space _ b _ (Finset.mem_filter.mp i).1).2
  unfold lt at *
  omega

end SquareFold.Units.Arc
