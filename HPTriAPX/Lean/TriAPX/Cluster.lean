module
public import TriAPX.Halo

/-! The two component inequalities and their simultaneous equality conditions.
Connectedness is stated using cuts so no planar topology is needed. -/
@[expose] public section
namespace TriAPX
open Finset

structure Joined (X : Finset Site) : Prop where
  ne : X.Nonempty
  cross : ∀ Y ⊆ X, Y.Nonempty → Y ≠ X →
    ∃ x ∈ X, x ∉ Y ∧ ∃ y ∈ Y, Adj x y

theorem inside_singleton (x : Site) : inside {x} = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro ⟨a,d⟩ h
  obtain ⟨h₁,h₂⟩ := mem_filter.mp h
  obtain ⟨ha,hd⟩ := mem_product.mp h₁
  have e : a+d = x := mem_singleton.mp h₂
  have g : a = x := mem_singleton.mp ha
  exact (show Adj a (a+d) by simpa only [Adj, add_sub_cancel_left] using hd).ne (g.trans e.symm)

theorem halo_singleton (x : Site) : (halo {x}).card ≤ 7 := by
  rw [halo, singleton_biUnion]
  simpa only [card_singleton,around_card] using card_union_le ({x} : Finset Site) (around x)

def weight (X : Finset Site) : ℕ := (inside X).card + 2*(halo X).card

theorem weight_step {Y : Finset Site} {x y : Site} (h : y ∈ Y) (a : Adj x y)
    (d : (link Y x).card ≤ 4) : weight (insert x Y) ≤ weight Y + 8 := by
  have := halo_insert (link_pos h a) d
  have := inside_insert Y x
  unfold weight
  omega

variable {X : Finset Site}

theorem Joined.growth (c : Joined X) (sp : Sparse X)
    {Y : Finset Site} (sub : Y ⊆ X) (ny : Y.Nonempty) :
    weight X + 8 * Y.card ≤ weight Y + 8 * X.card := by
  let family := X.powerset.filter fun Z =>
    0 < Z.card ∧ weight Z + 8*Y.card ≤ weight Y + 8*Z.card
  have ne : family.Nonempty :=
    ⟨Y,mem_filter.mpr ⟨mem_powerset.mpr sub, card_pos.mpr ny, le_rfl⟩⟩
  obtain ⟨Z,hz,maxZ⟩ := exists_max_image family card ne
  obtain ⟨mz,pz,h⟩ := mem_filter.mp hz
  by_cases e : Z = X
  · exact e ▸ h
  have sz := mem_powerset.mp mz
  obtain ⟨x,hx,out,y,hy,a⟩ := c.cross Z sz (card_pos.mp pz) e
  have d := (card_le_card (link_mono sz x)).trans (sp x hx)
  have step := weight_step hy a d
  have eq := card_insert_of_notMem out
  have mem : insert x Z ∈ family := by
    exact mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx sz), by omega, by omega⟩
  have := maxZ _ mem
  omega

theorem Joined.halo_bound (c : Joined X) (sp : Sparse X) :
    (inside X).card + 2 * (halo X).card ≤ 8 * X.card + 6 := by
  obtain ⟨x,hx⟩ := c.ne
  have h := c.growth sp (singleton_subset_iff.mpr hx) (singleton_nonempty x)
  rw [weight,weight,inside_singleton,card_empty,card_singleton] at h
  have := halo_singleton x
  omega

theorem Joined.active (c : Joined X) (big : 1 < X.card) :
    ∀ x ∈ X, 0 < (link X x).card := by
  intro x hx
  have ne : ({x} : Finset Site) ≠ X := by
    intro e
    rw [← e,card_singleton] at big
    omega
  obtain ⟨y,hy,_,z,hz,a⟩ := c.cross _ (singleton_subset_iff.mpr hx) (singleton_nonempty x) ne
  obtain rfl := mem_singleton.mp hz
  exact link_pos hy a.symm

theorem Joined.combined (c : Joined X) (sp : Sparse X) (big : 1 < X.card) :
    (inside X).card + (halo X).card ≤ 6 * X.card := by
  have := c.halo_bound sp
  have := support_bound c.ne sp (c.active big)
  omega

theorem Joined.tight (c : Joined X) (sp : Sparse X) (big : 1 < X.card)
    (eq : (inside X).card + (halo X).card = 6 * X.card) :
    (inside X).card + 6 = 4 * X.card ∧ (halo X).card = 2 * X.card + 6 := by
  have := c.halo_bound sp
  have := support_bound c.ne sp (c.active big)
  omega

end TriAPX
