module
public import Ratio.Halo
public import Mathlib.Tactic.Linarith

/-! Bounding the size of a set from three projections. Removing the
lowest row and leftmost column costs at most one site per diagonal. -/
@[expose] public section
namespace Ratio
open Finset

def diag (p : Site) : ℤ := p.1 - p.2

theorem pair_bound (X : Finset Site) (f g : Site → ℤ)
    (inj : Function.Injective fun p => (f p,g p)) :
    X.card ≤ (X.image f).card * (X.image g).card := by
  rw [← card_product]
  apply card_le_card_of_injOn (fun p => (f p,g p))
  · intro p hp
    exact mem_product.mpr ⟨mem_image_of_mem _ hp, mem_image_of_mem _ hp⟩
  · exact inj.injOn

theorem remove_pair {X : Finset Site} (ne : X.Nonempty) :
    ∃ Y ⊆ X, (Y.image Prod.fst).card < (X.image Prod.fst).card ∧
      (Y.image Prod.snd).card < (X.image Prod.snd).card ∧
      X.card ≤ Y.card + (X.image diag).card := by
  obtain ⟨a,ha,ma⟩ := exists_min_image X Prod.fst ne
  obtain ⟨b,hb,mb⟩ := exists_min_image X Prod.snd ne
  let Y := X.filter fun p => a.1 < p.1 ∧ b.2 < p.2
  have sub : Y ⊆ X := filter_subset ..
  refine ⟨Y,sub,?_,?_,?_⟩
  · refine card_lt_card ⟨image_mono _ sub,fun h => ?_⟩
    obtain ⟨y,hy,eq⟩ := mem_image.mp (h (mem_image_of_mem _ ha))
    exact (mem_filter.mp hy).2.1.ne eq.symm
  · refine card_lt_card ⟨image_mono _ sub,fun h => ?_⟩
    obtain ⟨y,hy,eq⟩ := mem_image.mp (h (mem_image_of_mem _ hb))
    exact (mem_filter.mp hy).2.2.ne eq.symm
  · have le : (X \ Y).card ≤ (X.image diag).card := by
      apply card_le_card_of_injOn diag
      · exact fun p hp => mem_image_of_mem _ (mem_sdiff.mp hp).1
      intro p hp q hq e
      obtain ⟨x,u⟩ := mem_sdiff.mp hp
      obtain ⟨y,v⟩ := mem_sdiff.mp hq
      have px := ma _ x
      have py := mb _ x
      have qx := ma _ y
      have qy := mb _ y
      have pu : ¬(a.1 < p.1 ∧ b.2 < p.2) := fun t => u (mem_filter.mpr ⟨x,t⟩)
      have qv : ¬(a.1 < q.1 ∧ b.2 < q.2) := fun t => v (mem_filter.mpr ⟨y,t⟩)
      unfold diag at e
      exact Prod.ext (by omega) (by omega)
    have := card_sdiff_add_card_eq_card sub
    omega

theorem grid_cut (X : Finset Site) (k : ℕ) :
    ∃ Y ⊆ X, (Y.image Prod.fst).card ≤ (X.image Prod.fst).card - k ∧
      (Y.image Prod.snd).card ≤ (X.image Prod.snd).card - k ∧
      X.card ≤ Y.card + k * (X.image diag).card := by
  induction k with
  | zero => exact ⟨X,Subset.rfl,by simp⟩
  | succ k ih =>
    obtain ⟨Y,sub,a,b,c⟩ := ih
    rw [Nat.add_mul,one_mul]
    by_cases h : Y.Nonempty
    · obtain ⟨Z,s,x,y,l⟩ := remove_pair h
      have := card_le_card (image_mono (f := diag) sub)
      exact ⟨Z,s.trans sub,by omega,by omega,by omega⟩
    rw [not_nonempty_iff_eq_empty.mp h,card_empty] at c
    exact ⟨∅,empty_subset _,by simp; omega⟩

theorem grid_size (X : Finset Site) (k : ℕ) :
    X.card ≤ ((X.image Prod.fst).card - k) * ((X.image Prod.snd).card - k) +
      k * (X.image diag).card := by
  obtain ⟨Y,_,a,b,c⟩ := grid_cut X k
  have bound := pair_bound Y Prod.fst Prod.snd (fun _ _ h => h)
  exact c.trans (Nat.add_le_add_right (bound.trans (Nat.mul_le_mul a b)) _)

theorem unbalanced (a b c t : ℕ) (h : a + b ≤ c) (p : t ≤ a*b) :
    12*t ≤ (a+b+c)^2 + 3 := by
  have r : (2*(a+b))^2 ≤ (a+b+c)^2 := Nat.pow_le_pow_left (by omega) _
  have sq : 2*a*b ≤ a^2+b^2 := by
    zify
    nlinarith [sq_nonneg ((a : ℤ) - b)]
  nlinarith

theorem grid_arithmetic (a b c t : ℕ)
    (bound : ∀ k, t ≤ (a-k)*(b-k) + k*c) :
    12*t ≤ (a+b+c)^2 + 3 := by
  by_cases lo : a + b ≤ c
  · exact unbalanced a b c t lo (by simpa using bound 0)
  by_cases ab : a+c ≤ b
  · have h := unbalanced a c b t ab (by simpa using bound a)
    rwa [add_right_comm] at h
  by_cases ba : b+c ≤ a
  · have h := unbalanced b c a t ba (by simpa using bound b)
    rwa [add_comm (b+c),← add_assoc] at h
  let k := (a+b-c)/2
  have e := bound k
  have x : k ≤ a := by unfold k; omega
  have y : k ≤ b := by unfold k; omega
  have parity : a+b = c+2*k ∨ a+b = c+2*k+1 := by unfold k; omega
  have d : ((a:ℤ)+b-c-2*k)^2 ≤ 1 := by
    rcases parity with h|h
    · rw [show (a:ℤ)+b-c-2*k = 0 by omega]; decide
    · rw [show (a:ℤ)+b-c-2*k = 1 by omega]; decide
  zify [x,y] at e ⊢
  nlinarith only [e,d,sq_nonneg ((a:ℤ)-b),sq_nonneg ((a:ℤ)-c),sq_nonneg ((b:ℤ)-c)]

theorem projection_bound (X : Finset Site) :
    12 * X.card ≤ ((X.image Prod.fst).card + (X.image Prod.snd).card +
      (X.image diag).card)^2 + 3 :=
  grid_arithmetic _ _ _ _ (grid_size X)

end Ratio
