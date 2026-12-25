module

public import HP3D.SixSource

/-! Reserve every possible guarded spill at once. The resulting row regions are mutually disjoint, independently of the chosen payments. -/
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
  {a : ι → Fin s} {i j : ι} {w : Cell}

def permit (F : FaceRows ι t) (a : ι → Fin s) (i : ι) : Line.Permission :=
  fun u z => z=F.level i ∨ ∃ r : Reservation,
    r.x=u ∧ r.z=F.level i ∧ r.Guarded (F.free a) ∧
      r.z-r.route.backwardReach ≤ z ∧ z ≤ r.z+r.route.forwardReach

def region (F : FaceRows ι t) (a : ι → Fin s) (i : ι) :=
  Line.box (F.permit a i) ((F.panel i).left (a i)) (F.level i) (F.panel i).line

theorem spill (h : w ∈ F.region a i) (e : w 2 ≠ F.level i) :
    3 ≤ w 1 ∧ F.free a (w 0) (w 2) ∧
    ∃ r : Reservation, r.z=F.level i ∧ r.Guarded (F.free a) ∧ r.zone (w 0) (w 2) := by
  obtain ⟨y,u,_,v,t⟩ := (Line.bounds h).2.2.2.2.2.2 e
  obtain ⟨r,rfl,p,q,d⟩ := t.resolve_left e
  have c : r.zone (w 0) (w 2) := ⟨v,d⟩
  exact ⟨y,q.spill c (p.symm ▸ e),r,p,q,c⟩

theorem avoids (h : w ∈ F.region a i) (e : w 2 ≠ F.level i)
    (u : w ∈ F.region a j) : w 2 ≠ F.level j := by
  intro eq
  obtain ⟨d,⟨l,f,v⟩,_⟩ := spill h e
  obtain rfl := F.separate (f.trans eq)
  exact (by have := Line.exposed u eq v; omega)

theorem separate_rows (h : i ≠ j) : Disjoint (F.region a i) (F.region a j) := by
  apply Set.disjoint_left.mpr
  intro w p q
  have b : F.level i ≠ F.level j := F.separate.ne h
  have e : w 2 ≠ F.level i := by
    intro f
    exact avoids q (f ▸ b) p f
  obtain ⟨_,_,r,l,g,u⟩ := spill p e
  obtain ⟨_,_,t,d,y,v⟩ := spill q (avoids p e q)
  exact g.separate y (fun z => (b (l.symm.trans (z.trans d))).elim) u v

noncomputable def pool [Fintype ι] (F : FaceRows ι t) (a : ι → Fin s) :=
  Finset.univ.biUnion fun i =>
    Line.kept ((F.panel i).left (a i)) (F.level i) (F.panel i).line

theorem enough [Fintype ι] : Full (F.free a) (F.pool a) := by
  rintro x z ⟨i,rfl,h⟩ v l r
  exact mem_biUnion.mpr ⟨i,mem_univ _,Line.donor h _ _ ⟨l,r⟩⟩

end FaceRows
end

end Tiles

end HP3D.Profile.Runs
