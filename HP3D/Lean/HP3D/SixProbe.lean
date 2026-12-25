module

public import HP3D.SixWindow

/-! Read shifted target panels on a face. A probe tests distinct neighboring rows at the required displacements and the oriented triple on the nearest one. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

open Returns Columns
noncomputable section

structure FaceRows (ι : Type) (t : Sample) where
  panel : ι → Panel t
  level : ι → ℤ
  separate : Function.Injective level

namespace FaceRows

variable {ι : Type} {t : Sample} {s m : ℕ} {x z : ℤ} {f : Bool} {F : FaceRows ι t}

def free (F : FaceRows ι t) (a : ι → Fin s) (x z : ℤ) :=
  ∃ i, F.level i=z ∧ (F.panel i).free x (a i)

theorem blocked {i : ι} {a : ι → Fin s}
    (h : (F.panel i).line.Source ((F.panel i).left (a i)) x)
    {u : ℤ} (d : u=x ∨ u=x+1) : ¬F.free a u (F.level i) := by
  rintro ⟨j,e,g⟩
  obtain rfl := F.separate e
  exact Line.blocked h d g

def next (z : ℤ) (f : Bool) (j : ℕ) :=
  if f then z+(j+1:ℤ) else z-(j+1:ℤ)

structure Ray (F : FaceRows ι t) (s m : ℕ) (x z : ℤ) (f : Bool) where
  row : ℕ → ι
  atRow : ∀ i ≤ m, F.level (row i) = next z f i
  fits : ∀ i ≤ m, (F.panel (row i)).margin s x

namespace Ray

variable (p : F.Ray s m x z f)

def mark (side : Bool) : Returns.Probe ι (Fin s) where
  row := p.row
  free i := if h : i ≤ m then ((F.panel _).window (p.fits i h)).sees pairMask else fun _ => false
  extra := ((F.panel _).window (p.fits 0 (by omega))).sees
    (tripleMask (xor side (F.panel (p.row 0)).rev))
  implies := by
    intro b e
    rw [dite_eq_left (Nat.zero_le _)]
    exact Window.subset _ _ _ e

theorem reads (side : Bool) : Reads t m (p.mark side) := by
  refine ⟨fun i e => ⟨(F.panel _).window (p.fits i e),?_⟩,(F.panel _).window (p.fits 0 (by omega)),xor side (F.panel (p.row 0)).rev,rfl⟩
  simp [mark,e]

theorem fresh (side : Bool) : (p.mark side).Fresh m := by
  intro i j a b e
  have u := p.atRow i (by omega)
  have v := p.atRow j b
  change p.row j = p.row i at e
  rw [e] at v
  cases f <;> simp [next] at u v <;> omega

theorem away (side : Bool) {i : ι} (d : F.level i = z) : (p.mark side).Away m i := by
  intro j b e
  have u := p.atRow j b
  change p.row j = i at e
  rw [e,d] at u
  cases f <;> simp [next] at u <;> omega

theorem pair (side : Bool) {a : ι → Fin s} {i : ℕ} (e : i ≤ m)
    (h : Join.succeeds (p.mark side) a i) {u : ℤ} (d : u=x ∨ u=x+1) :
    F.free a u (next z f i) := by
  simp only [Join.succeeds,mark,dite_eq_left e] at h
  have g := (F.panel _).success (p.fits i e) h
  exact ⟨_,p.atRow i e,by rcases d with rfl|rfl; exact g.1; exact g.2⟩

theorem triple (side : Bool) {a : ι → Fin s}
    (h : (p.mark side).extra (a ((p.mark side).row 0)) = true) :
    F.free a (x+(if side then -1 else 2)) (next z f 0) :=
  ⟨_,p.atRow _ (Nat.zero_le _),(F.panel _).success3 (p.fits 0 (by omega)) side h⟩

end Ray
end FaceRows
end

end Tiles

end HP3D.Profile.Runs
