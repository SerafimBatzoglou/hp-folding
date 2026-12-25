module

public import HP3D.SixProbe

/-! Assemble distinct backward and forward rows into one actual return request, with the mandated orientation of the optional third column. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

open Returns Columns
noncomputable section
namespace FaceRows

variable {ι : Type} {t : Sample} {F : FaceRows ι t} {s : ℕ} {i : ι} {x : Fin s → ℤ}

structure Neighbors (F : FaceRows ι t) (i : ι) (x : Fin s → ℤ) where
  back : ∀ b, F.Ray s 7 (x b) (F.level i) false
  front : ∀ b, F.Ray s 5 (x b) (F.level i) true

namespace Neighbors
variable (R : F.Neighbors i x) {k : ℕ}

def source (k : ℕ) : Returns.Probe.Source ι (Fin s) where
  row := i
  back b := (R.back b).mark false
  front b := (R.front b).mark (decide (k < 4))
  valid := by
    intro b
    refine ⟨(R.back b).fresh _,(R.front b).fresh _,?_⟩
    intro u hu v hv e
    change (R.front b).row v = (R.back b).row u at e
    have l := (R.back b).atRow u hu
    have r := (R.front b).atRow v hv
    rw [e] at r
    simp [next] at l r
    omega
  disjoint := fun b => ⟨(R.back b).away _ rfl,(R.front b).away _ rfl⟩

def request (e : 0 < k) (plus hh : Bool) : Returns.Join ι (Fin s) :=
  ⟨R.source k,k,e,plus,hh⟩

theorem read (e : 0 < k) (plus hh : Bool) : Addressed t (R.request e plus hh) :=
  fun b => ⟨(R.back b).reads _,(R.front b).reads _⟩

theorem right (e : 0 < k) (plus hh : Bool) (a : ι → Fin s) :
    (R.request e plus hh).Extras a (x (a i)) (F.level i) (F.free a) := by
  constructor
  · intro h
    exact (R.back (a i)).triple false (a:=a) h
  intro h
  have q := (R.front (a i)).triple (decide (k < 4)) (a:=a) h
  change F.free a (x (a i) + LocalPath.extraX k) (F.level i+1)
  by_cases d : k < 4 <;> simpa [next,LocalPath.extraX,d] using q

theorem correct (e : 0 < k) (plus hh : Bool) (a : ι → Fin s)
    (h : (F.panel i).line.Source ((F.panel i).left (a i)) (x (a i))) :
    (R.request e plus hh).Accurate a (x (a i)) (F.level i) (F.free a) := by
  intro u d
  refine ⟨blocked h d,fun j hj b => ?_,fun j hj b => ?_⟩
  · exact (R.back (a i)).pair false (a:=a) (i:=j) (by omega) b d
  exact (R.front (a i)).pair (decide (k < 4)) (a:=a) (i:=j) (by omega) b d

end Neighbors

end FaceRows
end

end Tiles

end HP3D.Profile.Runs
