module

public import HP3D.ReturnSlots

/-! Internal geometric edges at separated representatives are disjoint from all restored chain bonds. The donor links can use consecutive residues. -/
@[expose] public section
namespace HP3D.Profile.Runs.Returns
open Finset Filter Topology
open scoped Classical


namespace LocalPath
open Grid Lower FccHP Face

noncomputable def mark (w : Gaps) (v : Track) :=
  (((range (Lower.span w+1)).filter (Inside w)).image fun i => site (v i))

def edge (v : Track) (i : ℕ) : Bond := (site (v i),site (v (i+1)))

def Sparse (τ : ℕ → Prop) := ∀ i, τ i → ¬τ (i+1)

def Seen (τ : ℕ → Prop) (v : Track) (B : Finset Site) :=
  ∀ z ∈ B, ∃ i, τ i ∧ site (v i) = z

variable {w : Gaps} {v : Track} {i : ℕ} {B D : Finset Site} {τ : ℕ → Prop}
  {s : Set Cell} {x y : Cell}

theorem mark_mem (h : Inside w i) (v : Track) : site (v i) ∈ mark w v :=
  mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr (by have := h.2.1; omega),h⟩,rfl⟩

theorem mark_seen (w : Gaps) (v : Track) : Seen (Inside w) v (mark w v) := by
  intro z h
  obtain ⟨i,q,rfl⟩ := mem_image.mp h
  exact ⟨i,(mem_filter.mp q).2,rfl⟩

theorem Seen.sub (u : Seen τ v B) (h : ∀ i, τ i → Inside w i) : B ⊆ mark w v := by
  intro z a
  obtain ⟨i,l,rfl⟩ := u _ a
  exact mark_mem (h _ l) v

theorem slot_edges (b : Buffered w) (t : Trace s x y (Lower.span w) v)
    (p : Simple v (Lower.span w)) :
    Directed ((slots w).image (edge v)) (mark w v) ∧
    ((slots w).image (edge v)).card = w.length - positives w := by
  have eq {i j : ℕ} (l : i ≤ Lower.span w) (r : j ≤ Lower.span w)
      (f : site (v i) = site (v j)) := p i l j r (site_injective f)
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro z h
    obtain ⟨i,a,rfl⟩ := mem_image.mp h
    obtain ⟨u,d⟩ := internal b a
    exact bond_mem.mpr ⟨mark_mem u _,mark_mem d _,t.step _ (at_slot a).1⟩
  · intro z h g
    obtain ⟨i,a,rfl⟩ := mem_image.mp h
    obtain ⟨j,d,u⟩ := mem_image.mp g
    have f := eq (at_slot d).1.le (at_slot a).1 (congrArg Prod.fst u)
    have e := eq (at_slot d).1 (at_slot a).1.le (congrArg Prod.snd u)
    omega
  rw [card_image_of_injOn]
  · have := slots_count w; omega
  intro i a j b h
  exact eq (at_slot a).1.le (at_slot b).1.le (congrArg Prod.fst h)

theorem restore (b : Buffered w) (t : Trace s x y (Lower.span w) v)
    (p : Simple v (Lower.span w)) (u : Seen τ v B) (h : ∀ i, τ i → Inside w i)
    (e : Sparse τ) :
    2*(w.length - positives w) + volume B ≤ volume (mark w v) := by
  obtain ⟨a,d⟩ := slot_edges b t p
  have sub := u.sub h
  have inc : bonds B B ⊆ bonds (mark w v) (mark w v) := by
    rintro ⟨x,y⟩ q
    obtain ⟨l,r,g⟩ := bond_mem.mp q
    exact bond_mem.mpr ⟨sub l,sub r,g⟩
  have f : Separate ((slots w).image (edge v)) (bonds B B) := by
    intro z hz
    obtain ⟨i,l,rfl⟩ := mem_image.mp hz
    have m := (at_slot l).1
    have z {j : ℕ} (r : j ≤ Lower.span w) (d : site (v j) ∈ B) : τ j := by
      obtain ⟨k,g,r'⟩ := u _ d
      have := (h _ g).2.1
      rwa [← p k (by omega) _ r (site_injective r')]
    exact ⟨fun w => e i (z m.le (bond_mem.mp w).1) (z m (bond_mem.mp w).2.1),
      fun w => e i (z m.le (bond_mem.mp w).2.1) (z m (bond_mem.mp w).1)⟩
  have q := a.with_extra inc f
  rw [d,bonds_card] at q
  exact q

end LocalPath

end HP3D.Profile.Runs.Returns
