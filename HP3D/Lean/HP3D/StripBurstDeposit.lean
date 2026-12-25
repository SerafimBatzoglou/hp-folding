module

public import HP3D.StripBurstBundle
public import HP3D.StripBurstLink

/-! A raw entry selected from a verified book pays a new request, without handling any coordinates during replay. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles

namespace Detour.Library

namespace Burst

/-- An interior ending just before the current exit. -/
structure Deposit where
  side : Bool
  row : ℕ
  u : Flags
  fee : ℤ

def Deposit.Valid (d : Deposit) (t : Bool → List Shape) (F : Menu) :=
  ∃ i, (t d.side)[d.row]?=some i ∧ i.fits d.u ∧ F d.u i.i d.fee

def Deposit.pays (d : Deposit) (i j : Shape) (x : Bool) (price : ℤ)
    (k : ℕ) (r : ℤ) : Bool :=
  let e := i.field k
  decide (e ≠ 255 ∧ (128 ≤ e → x=true) ∧
    r + price ≤ d.fee + 200*((j.base:ℤ) + e%128))

def Served (x y z : Bool) (F : Menu) (j : ℕ) (s : ℤ) :=
  ∃ u i r v, F u i r ∧ u.length=(entry i).count ∧ u.length ≤ 27 ∧
    available i u 0 ∧ Join i j x v ∧ s+bill10 x y z ≤ r+200*(prepaid j+v)

theorem Deposit.served {t : Bool → List Shape} {F : Menu}
    {x y z : Bool} {d : Deposit} {k : ℕ} {i j : Shape} {r : ℤ}
    (b : Book t) (e : (t d.side)[d.row]?=some i) (f : (t (!d.side))[k]?=some j)
    (h : i.fits d.u) (v : F d.u i.i d.fee)
    (g : d.pays i j x (bill10 x y z) k r) :
    Served x y z F j.i r := by
  simp only [pays,decide_eq_true_eq] at g
  obtain ⟨a,l,m⟩ := Shape.valid (b.row e) h
  refine ⟨d.u,i.i,d.fee,i.field k%128,v,a,l,m,b.link e f g.1 g.2.1,?_⟩
  rw [Shape.normalize (b.row f)]
  exact g.2.2

end Burst

end Detour.Library
end HP3D.Profile.Runs.Strip
