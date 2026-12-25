module

public import HP3D.SixGuard

/-! The contour detour works at every external boundary, including empty inner run lists and rows near the boundary. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

open Returns Columns
noncomputable section
namespace FaceRows

variable {ι : Type} {t : Sample} {F : FaceRows ι t} {s : ℕ}
  {a : ι → Fin s} {i : ι} {w : Gaps} {u : ℤ} {l r : Chunk} {D : Finset Site}

def PathAt (F : FaceRows ι t) (a : ι → Fin s) (i : ι) (D : Finset Site)
    (u : ℤ) (l : Chunk) (w : Gaps) (r : Chunk) (n : ℕ) :=
  Line.Fits (F.permit a i) D (F.level i) (fun _ => n) u l w r

theorem include_zone {p : Reservation} (ex : p.x=u) (ez : p.z=F.level i)
    (h : p.Guarded (F.free a)) (y y' : ℤ) :
    Returns.Layout.reserved p y y' ⊆ Line.link (F.permit a i) u (F.level i) y y' := by
  rintro v ⟨⟨b,d⟩,g,t⟩
  refine ⟨by rwa [← ex],.inr ⟨p,ex,ez,h,d⟩,?_,?_⟩
  · rwa [← ex,← ez]
  rwa [← ez]

theorem detour (b : LocalPath.Buffered w) (p : 1 ≤ positives w) (d : Facing l r) :
    F.PathAt a i D u l w r 0 := by
  let k := positives w-1
  have z := LocalPath.detour b d.depths (k:=k) (by unfold k; omega) (0,false) (0,false) false
  have t := deliver z
  let x := translate u (F.level i)
  have g : ∀ v ∈ Returns.Face.Allowed l.last r.first 0 0,
      x.pos v ∈ Line.link (F.permit a i) u (F.level i) l.last r.first := by
    rintro v ⟨h,l',r',q,_⟩
    simp [x,translate,Frame.pos,Line.link]
    have e : v 2=0 := by omega
    simp [e,permit]
    omega
  have y := t.transform _ g
  unfold x at y
  rw [coord,coord,add_zero,add_zero] at y
  have c : positives w ≤ w.length := by have := LocalPath.slots_count w; omega
  apply y.mono (Set.Subset.refl _) (by unfold k; omega) (empty_subset _) _ le_rfl
  simp [Frame.carry,LocalPath.stock]

end FaceRows
end

end Tiles

end HP3D.Profile.Runs
