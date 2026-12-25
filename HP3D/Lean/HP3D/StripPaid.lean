module

public import HP3D.StripBonds

/-! Restore every covalent bond on a collapsed path. For a single skipped H at either entrance we may instead charge all links from that site to a designated donor set. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


variable {s : Set Cell} {w : Gaps} {x y a b : Cell} {k n : ℕ}

def due (w : Gaps) : ℕ :=
  if 2 ≤ Lower.span w then w.length - positives w else 0

theorem restore (h : Wire s x y (Lower.span w) k) :
    Built w s x y k ∅ {site x,site y} (due w) := by
  unfold due
  split
  next e =>
    obtain ⟨v,t,p,g⟩ := h
    obtain ⟨c,d⟩ := omitted p t e
    refine ⟨Depth.inner w v,?_,by simp,?_,?_,c⟩
    · rw [empty_union]
      refine ⟨v,t,p,g,?_⟩
      intro u r
      obtain ⟨i,z,rfl⟩ := mem_image.mp r
      obtain ⟨j,_,f⟩ := mem_filter.mp z
      exact ⟨i,(mem_range.mp j).le,f,rfl⟩
    · exact fun u => disjoint_left.mp d u (by simp)
    exact fun u => disjoint_left.mp d u (by simp)
  exact keep ((endpoints w h).mono (Set.Subset.refl _) le_rfl (empty_subset _)) _

theorem due_eq {w : Gaps} (h : 2 ≤ w.length) :
    due w + positives w = w.length := by
  rw [due,ite_eq_left (h.trans (Sweep.span_le w)),Nat.sub_add_cancel (pos_le _)]

theorem Span.paid (p : Span s x y a b n k) (D : Finset Site) :
    Built [0,n] s x y (k+2) ∅ D (links {site a} D) := by
  have f : a≠y := by
    obtain ⟨_,t,_⟩ := p.middle
    exact (t.start ▸ t.inside _ (Nat.zero_le _) : a ∈ {v | v ∈ s ∧ v≠x ∧ v≠y}).2.2
  refine ⟨{site a},by rw [empty_union]; exact p.first,by simp,?_,?_,by omega⟩
  · exact fun e => step_ne p.enter (site_injective (mem_singleton.mp e))
  exact fun e => f (site_injective (mem_singleton.mp e).symm)

theorem Span.paidLast (p : Span s x y a b n k) (D : Finset Site) :
    Built [n,0] s x y (k+2) ∅ D (links {site b} D) := (p.flip.paid D).reverse

namespace Bend
variable {u v : ℤ}

theorem ordinary (h : allowed u v) (z : ℤ) (a : 0 < w.length)
    (b : u<v → 2 ≤ Lower.span w) :
    Built w (room u v z) (pt u 0 z) (pt v 0 (z+1)) 134 ∅
      {site (pt u 0 z),site (pt v 0 (z+1))} (due w) :=
  restore (wire h z (a.trans_le (Sweep.span_le _)) b)

theorem first (h : allowed u v) (z : ℤ) (n : ℕ) (D : Finset Site) :
    Built [0,n] (room u v z) (pt u 0 z) (pt v 0 (z+1)) 134 ∅ D
      (links {site (firstAt u v z n)} D) := (spans h z n).paid D

theorem lastPay (h : allowed u v) (z : ℤ) (n : ℕ) (D : Finset Site) :
    Built [n,0] (room u v z) (pt u 0 z) (pt v 0 (z+1)) 134 ∅ D
      (links {site (lastAt u v z n)} D) := (spans h z n).paidLast D

end Bend

end HP3D.Profile.Runs.Strip
