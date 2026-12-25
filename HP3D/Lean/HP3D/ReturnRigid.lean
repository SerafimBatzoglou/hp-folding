module

public import HP3D.ReturnCombine

/-! Transport a paid path by translation or central inversion. Apply the same action to the shared donor set. -/
@[expose] public section
namespace HP3D.Profile.Runs.Returns
open Finset Filter Topology
open scoped Classical


namespace Layout
open Grid Lower FccHP

structure Frame where
  d : Cell
  rev : Bool

namespace Frame

def pos (f : Frame) (x : Cell) := if f.rev then f.d-x else f.d+x
def atSite (f : Frame) (u : Site) := if f.rev then site f.d-u else site f.d+u
def carry (f : Frame) (B : Finset Site) := B.image f.atSite
def dir (f : Frame) (u : Site) := if f.rev then -u else u

theorem inject (f : Frame) : Function.Injective f.atSite := by
  intro a b
  cases e : f.rev <;> simp [atSite,e]

theorem coord (f : Frame) (x : Cell) : site (f.pos x) = f.atSite (site x) := by
  cases e : f.rev <;> simp [pos,atSite,e]

theorem difference (f : Frame) (a b : Site) : f.atSite a-f.atSite b = f.dir (a-b) := by
  cases e : f.rev <;> simp [atSite,dir,e]

theorem adj (f : Frame) (x y : Site) : Adj (f.atSite x) (f.atSite y) ↔ Adj x y := by
  cases e : f.rev
  · simp [atSite,Adj,e]
  have a : Adj (f.atSite x) (f.atSite y) ↔ Adj y x := by simp [atSite,Adj,e]
  exact a.trans ⟨adj_symm,adj_symm⟩

theorem count (f : Frame) (B D : Finset Site) :
    links (f.carry B) (f.carry D) = links B D := by
  simp only [links_sum,carry,sum_image f.inject.injOn,adj]

theorem cost (f : Frame) {p : Path} {k : ℕ} (h : Short k p) :
    Short k (p.map f.dir) := by
  obtain ⟨l,e,rfl⟩ := h
  refine ⟨l.map (fun r => (r.1,f.dir r.2)),by simpa using e,?_⟩
  clear e
  induction l with
  | nil => rfl
  | cons r l ih => simp [expand] at ih ⊢; exact ih

end Frame

variable {a : Gaps} {s t : Set Cell} {x y : Cell} {k u : ℕ} {A B D : Finset Site}

theorem transform (p : Lower.Placed a s x y k B) (f : Frame)
    (h : ∀ b ∈ s, f.pos b ∈ t) :
    Lower.Placed a t (f.pos x) (f.pos y) k (f.carry B) := by
  obtain ⟨v,i,j,m,w⟩ := p
  refine ⟨fun l => f.pos (v l),⟨congrArg _ i.start,congrArg _ i.finish,
    fun _ e => h _ (i.inside _ e),?_⟩,?_,?_,?_⟩
  · intro l e
    rw [Step,f.coord,f.coord,f.adj]
    exact i.step _ e
  · intro l d n b eq
    have c := congrArg site eq
    simp only [Frame.coord] at c
    exact j l d n b (site_injective (f.inject c))
  · simpa only [steps,Frame.coord,Frame.difference,List.map_map,Function.comp_def] using f.cost m
  intro z hz
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hz
  obtain ⟨l,d,e,rfl⟩ := w r hr
  exact ⟨l,d,e,f.coord _⟩

theorem Built.transform (p : Built a s x y k A D u) (f : Frame)
    (h : ∀ b ∈ s, f.pos b ∈ t) :
    Built a t (f.pos x) (f.pos y) k (f.carry A) (f.carry D) u := by
  obtain ⟨C,l,d,b,e,r⟩ := p
  have v := Layout.transform l f h
  rw [Frame.carry,image_union] at v
  refine ⟨f.carry C,v,?_,?_,?_,?_⟩
  · apply disjoint_left.mpr
    intro z s t
    obtain ⟨i,p,rfl⟩ := mem_image.mp s
    obtain ⟨j,q,a⟩ := mem_image.mp t
    exact disjoint_left.mp d p ((f.inject a) ▸ q)
  · simpa [f.coord,Frame.carry,mem_image,f.inject.eq_iff] using b
  · simpa [f.coord,Frame.carry,mem_image,f.inject.eq_iff] using e
  change _ ≤ links _ _ + _
  rw [f.count,f.count]
  exact r

end Layout

end HP3D.Profile.Runs.Returns
