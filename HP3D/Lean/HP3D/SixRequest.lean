module

public import HP3D.SixDetour

/-! One request per rewarded join, chosen independently of all row shifts. Its realized payment equals the value used in the averaging proof. -/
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
  {i : ι} {w : Gaps} {x : Fin s → ℤ} {l r : Chunk} {k : ℕ}

theorem has_double (b : LocalPath.Buffered w) (p : positives w < w.length) :
    Returns.Face.Double w := by
  have y := LocalPath.slots_count w
  obtain ⟨i,h⟩ := card_pos.mp (show 0 < (LocalPath.slots w).card by omega)
  exact ⟨i,LocalPath.internal b h⟩

def PaysAt (F : FaceRows ι t) (i : ι) (x : Fin s → ℤ) (l : Chunk) (w : Gaps) (r : Chunk)
    (j : Returns.Join ι (Fin s)) :=
  Addressed t j ∧ j.k + 1 = positives w ∧
  (positives w < w.length → j.hh = true) ∧
  ∀ (a : ι → Fin s) (D : Finset Site), Full (F.free a) D →
    ∃ u : ℕ, (u:ℝ) = j.cash a ∧ F.PathAt a i D (x (a i)) l w r u

theorem paid (R : F.Neighbors i x)
    (h : ∀ b, (F.panel i).line.Source ((F.panel i).left b) (x b))
    (g : LocalPath.Buffered w) (p : positives w = k+1) (d : 0 < k) (e : Facing l r) :
    ∃ j, F.PaysAt i x l w r j := by
  let hh := decide (Returns.Face.Double w)
  obtain ⟨plus,y⟩ := LocalPath.ready g l.normal.2.2 ⟨r.normal.1,r.normal.2.1⟩ e.depths p
    (hh:=hh) (by simp [hh])
  let j := R.request d plus hh
  refine ⟨j,R.read d plus hh,p.symm,fun m => decide_eq_true (has_double g m),?_⟩
  intro a D f
  have t := R.correct d plus hh a (h _)
  obtain ⟨u,b,z⟩ := Returns.Layout.locate t (R.right d plus hh a) f y
  have c : k ≤ w.length := by have := LocalPath.slots_count w; omega
  exact ⟨u,b,z.mono (include_zone rfl rfl (Join.guarded t) _ _)
    (by change 30+10*k ≤ _; omega) (Subset.refl _) (Subset.refl _) le_rfl⟩

end FaceRows
end

end Tiles

end HP3D.Profile.Runs
