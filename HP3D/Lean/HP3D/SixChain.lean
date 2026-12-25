module

public import HP3D.SixMeet

/-! A chain has two free exterior pads. Connecting two disjoint chains uses only their inner pads and leaves both outer pads free. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

open Returns Columns Parse Accounts
noncomputable section
namespace Pads

def OpenAt (s : Set Cell) (p : Tip) := ∀ v ∈ s, v ∈ p.space → v=p.start

structure Chain (a : Gaps) (s : Set Cell) (p q : Tip) (k : ℕ)
    (A D : Finset Site) (u : ℕ) : Prop where
  first : p.space ⊆ s
  last : q.space ⊆ s
  separate : Disjoint p.space q.space
  use : ∃ t ⊆ s, Built a t p.start q.start k A D u ∧ OpenAt t p ∧ OpenAt t q

namespace Chain
variable {a b : Gaps} {s t : Set Cell} {p q r y : Tip}
  {k j u v : ℕ} {A B D : Finset Site}

theorem reverse (x : Chain a s p q k A D u) : Chain a.reverse s q p k A D u := by
  obtain ⟨m,h,g,l,d⟩ := x.use
  exact ⟨x.last,x.first,x.separate.symm,m,h,g.reverse,d,l⟩

theorem connect (x : Chain a s p q k A D u) (z : Chain b t r y j B D v)
    (sep : Disjoint s t) (w : Gaps) (e : q.Close r) (h : q.cost+r.cost < Lower.span w) :
    Chain (a++w++b) (s∪t) p y (k+9+j) (A∪B) D (u+v) := by
  have d := Set.disjoint_left.mp sep
  obtain ⟨s',a',i,c,m⟩ := x.use
  obtain ⟨t',b',o,n,f⟩ := z.use
  have g := Tip.bridge e (Disjoint.mono x.last z.first sep) h D
  have l := i.join g (by
    rintro b r (w|w)
    · exact m _ r w
    exact (d (a' r) (z.first w)).elim)
  have h' := l.join o (by
    rintro b (r|r|r) w
    · exact (d (a' r) (b' w)).elim
    · exact (d (x.last r) (b' w)).elim
    exact n _ w r)
  rw [union_empty,add_zero] at h'
  refine ⟨x.first.trans Set.subset_union_left,z.last.trans Set.subset_union_right,
    Disjoint.mono x.first z.last sep,_,?_,h',?_,?_⟩
  · rintro b ((r|r|r)|r)
    · exact .inl (a' r)
    · exact .inl (x.last r)
    · exact .inr (z.first r)
    exact .inr (b' r)
  · rintro b ((r|r|r)|r) w
    · exact c _ r w
    · exact (Set.disjoint_left.mp x.separate w r).elim
    · exact (d (x.first w) (z.first r)).elim
    exact (d (x.first w) (b' r)).elim
  rintro b ((r|r|r)|r) w
  · exact (d (a' r) (z.last w)).elim
  · exact (d (x.last r) (z.last w)).elim
  · exact (Set.disjoint_left.mp z.separate r w).elim
  exact f _ r w

end Chain

end Pads
end

end Tiles

end HP3D.Profile.Runs
