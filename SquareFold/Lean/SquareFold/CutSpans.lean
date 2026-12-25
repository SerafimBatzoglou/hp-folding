module

public import SquareFold.CutFan
public import SquareFold.Loop

/-! Bound the crossing columns of a path on a closed time interval.
Stacking in disjoint height bands takes a maximum, so the bound
does not grow with the number of layers. -/
@[expose] public section
namespace SquareFold.Sweep
open SquareHP Rung

def Narrow (p : ℤ → Site) (d : ℤ) (K : ℕ) :=
  ∀ y, ∃ s : Finset ℤ, s.card ≤ K ∧
    ∀ i, 0 ≤ i → i < d → Cross y (p i) (p (i+1)) → (p i).1 ∈ s

variable {K L : ℕ} {p : ℤ → Site} {n s d h x d' h' x' : ℤ} {F G J : Prop}

theorem Narrow.grow (a : Narrow p d K) (b : K ≤ L) : Narrow p d L := by
  intro y
  obtain ⟨s,t,ok⟩ := a y
  exact ⟨s,t.trans b,ok⟩

theorem Narrow.restrict {c : Loop n} (b : Narrow c.path n K) (w : Word)
    (len : (w.length:ℤ) ≤ n) (lo : 0 ≤ s) (hi : s < n) :
    Thin (c.restrict w len lo hi).pos (K*2) := by
  apply thin_of_columns
  intro y
  obtain ⟨t,a,v⟩ := b y
  refine ⟨t,a,fun i j e cross => ?_⟩
  obtain ⟨u,l⟩ := Loop.tick_bounds lo hi (Int.natCast_nonneg i.val) (by omega)
  apply v _ u l
  change Cross y (c.path (tick n s i.val)) (c.path (tick n s j.val)) at cross
  by_cases eq : (j.val:ℤ) = s
  · rw [show tick n s i.val+1=n by unfold tick; split <;> omega,c.end_start]
    rwa [show tick n s j.val=0 by unfold tick; split <;> omega] at cross
  rwa [show tick n s i.val+1=tick n s j.val by unfold tick; split_ifs <;> omega]

theorem Narrow.mirror (a : Narrow p d K) : Narrow (fun i => reflect (p i)) d K := by
  intro y
  obtain ⟨s,b,t⟩ := a y
  exact ⟨s.image (fun u => 1-u),Finset.card_image_le.trans b,fun i l r c =>
    Finset.mem_image.mpr ⟨_,t i l r c,rfl⟩⟩

theorem narrow_stack {a : Lane d h x F G} {b : Lane d' h' x' G J}
    (left : Narrow a.path d K) (right : Narrow b.path d' K) :
    Narrow (a.stack b).path (d+d') K := by
  intro y
  change ∃ t : Finset ℤ, t.card ≤ K ∧ ∀ i, 0 ≤ i → i < d+d' →
    Cross y (a.joinPath b i) (a.joinPath b (i+1)) → (a.joinPath b i).1 ∈ t
  by_cases cut : y ≤ h
  · obtain ⟨s,u,v⟩ := left y
    refine ⟨s,u,fun i l r c => ?_⟩
    by_cases e : i < d
    · rw [a.below b e.le,a.below b (by omega : i+1 ≤ d)] at c
      rw [a.below b e.le]
      exact v i l e c
    rw [a.above b (by omega : d ≤ i),a.above b (by omega : d ≤ i+1)] at c
    have := b.band (i-d) (by omega) (by omega)
    have := b.band (i+1-d) (by omega) (by omega)
    simp only [Cross,offset] at c
    omega
  obtain ⟨s,u,v⟩ := right (y-h)
  refine ⟨s.image (fun w => x+w),Finset.card_image_le.trans u,fun i l r c => ?_⟩
  by_cases e : i < d
  · rw [a.below b e.le,a.below b (by omega : i+1 ≤ d)] at c
    have := a.band i l e.le
    have := a.band (i+1) (by omega) (by omega)
    unfold Cross at c
    omega
  rw [a.above b (by omega : d ≤ i),a.above b (by omega : d ≤ i+1),
    show i+1-d=i-d+1 by omega] at c
  rw [a.above b (by omega : d ≤ i)]
  refine Finset.mem_image.mpr ⟨_,v (i-d) (by omega) (by omega) ?_,rfl⟩
  simp only [Cross,offset] at c ⊢
  omega

end SquareFold.Sweep
