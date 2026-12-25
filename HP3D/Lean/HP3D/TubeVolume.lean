module

public import HP3D.TubeRise

/-! Credits from overlapping triples add because a single shared site has zero volume. -/
@[expose] public section
namespace HP3D.Profile.Runs.Returns
open Finset Filter Topology
open scoped Classical


namespace Tube
open Grid Lower FccHP

theorem single_zero (x : Site) : volume {x} = 0 := by
  change links {x} {x} = 0
  rw [links_sum]
  simp [adj_irrefl]

theorem overlap {s t : Finset Site} {x : Site} (a : ∀ p ∈ s, p ∈ t → p=x) :
    volume s + volume t ≤ volume (s ∪ t) := by
  have z : volume (t ∩ s) = 0 := by
    apply Nat.eq_zero_of_le_zero
    rw [← single_zero x]
    apply volume_mono
    intro p h
    obtain ⟨u,v⟩ := mem_inter.mp h
    exact mem_singleton.mpr (a p v u)
  have d : Disjoint s (t \ s) := disjoint_sdiff_self_right
  have e : Disjoint (t ∩ s) (t \ s) := d.mono_left inter_subset_right
  have l := volume_union e
  rw [z,show t ∩ s ∪ t \ s = t by ext; simp] at l
  have q := volume_union d
  rw [show s ∪ t \ s = s ∪ t by ext; simp] at q
  have := links_mono (show t ∩ s ⊆ s from inter_subset_right)
    (Finset.Subset.refl (t \ s))
  omega

theorem pair_volume {x y : Cell} (h : Step x y) :
    2 ≤ volume {site x,site y} := by
  have e : site x ≠ site y := fun u => step_ne h (site_injective u)
  change 2 ≤ links _ _
  rw [links_sum]
  simp only [sum_insert (show site x ∉ ({site y} : Finset Site) by simpa),sum_singleton,
    adj_irrefl,ite_false,show Adj (site x) (site y) from h,show Adj (site y) (site x) from h.symm,ite_true]
  decide

def Earned (a : Gaps) (s : Set Cell) (x y : Cell) (k pay : ℕ) :=
  ∃ B, Lower.Placed a s x y k B ∧ 2*pay ≤ volume B

variable {a b : Gaps} {s t : Set Cell} {x y z : Cell} {k l u v : ℕ}

theorem witness {B : Finset Site} (p : Lower.Placed a s x y k B) {w : Site} (h : w ∈ B) :
    cell w ∈ s ∧ site (cell w) = w := by
  obtain ⟨_,f,_,_,e⟩ := p
  obtain ⟨i,d,_,rfl⟩ := e w h
  rw [cell_site]
  exact ⟨f.inside _ d,rfl⟩

theorem Earned.append (e : Earned a s x y k u) (f : Earned b t y z l v)
    (join : ∀ d ∈ s, d ∈ t → d=y) : Earned (a++b) (s∪t) x z (k+l) (u+v) := by
  obtain ⟨B,h,g⟩ := e
  obtain ⟨C,p,q⟩ := f
  refine ⟨_,h.append p join,?_⟩
  have d : ∀ w ∈ B, w ∈ C → w=site y := by
    intro w j i
    obtain ⟨a,r⟩ := witness h j
    rw [← r,join _ a (witness p i).1]
  have := overlap d
  omega

theorem triple_paid (x y : ℤ) (f : Bool) {a b : ℕ} (u : 0 < a) (v : 0 < b) :
    Earned [a,b] (box x y f (rise f a b)) (base x y f) (tip x y f (rise f a b)) 10 1 := by
  obtain ⟨m,c,_,_,l,r,e,d⟩ := triple x y f u v
  have h := endpoints [a] (by rw [show Lower.span [a] = a+1 by simp [Lower.span,body]]; exact l)
  have g := endpoints [b] (by rw [show Lower.span [b] = b+1 by simp [Lower.span,body]]; exact r)
  refine ⟨_,((h.append g e).mono d le_rfl (Finset.Subset.refl _)),?_⟩
  rcases c with j|j
  · exact (pair_volume j).trans (volume_mono subset_union_left)
  exact (pair_volume j).trans (volume_mono subset_union_right)

end Tube

end HP3D.Profile.Runs.Returns
