module
public import TriAPX.RoofInterval

/-! Height bounds on the unshortened floor chord and its roof
extend to all earlier items, including entire local disks. -/
@[expose] public section
namespace TriAPX
open Finset

theorem Enclosed.heights {X : Finset Site} {z v : Site} (h : Enclosed X z)
    (L : Site → Site) (unit : v ∈ dirs) (up : ∀ t, L (t+v) = L t + (0,1))
    {a b : ℤ} (rim : ∀ t ∈ X, a ≤ (L t).2 ∧ (L t).2 < b) :
    a ≤ (L z).2 ∧ (L z).2 < b := by
  obtain ⟨A,m,s⟩ := h
  have step (t : Site) : Adj t (t+v) := by rw [Adj,add_sub_cancel_left]; exact unit
  constructor
  · obtain ⟨t,ht,best⟩ := exists_min_image A (fun y => (L y).2) ⟨z,m⟩
    suffices r : t ∈ X from (rim t r).1.trans (best z m)
    by_contra n
    have e := step (t-v)
    rw [sub_add_cancel] at e
    have p := best _ (s t ht n _ e.symm)
    have q := up (t-v)
    rw [sub_add_cancel] at q
    rw [q,Prod.snd_add] at p
    omega
  obtain ⟨t,ht,best⟩ := exists_max_image A (fun y => (L y).2) ⟨z,m⟩
  suffices r : t ∈ X from lt_of_le_of_lt (best z m) (rim t r).2
  by_contra n
  have p := best _ (s t ht n _ (step t))
  rw [up,Prod.snd_add] at p
  omega

theorem Circuit.Registered.up {B : Circuit} {q : ℕ} {E R : ℤ}
    (h : B.Registered q E R) (t : Site) :
    B.roofMap q E R (t + vec (B.readCorners q E R).1) = B.roofMap q E R t + (0,1) := by
  simp only [Circuit.roofMap,add_sub_right_comm t,axesMap.add,axesMap.vertical h.directions]
  rw [add_right_comm]

namespace Placed
variable {w : Word} {f : Fold w} {D : RoofData f} {C : Chord D.pair}
    {E R x y d H : ℤ} {s : ℕ} (p : Placed D C E R x y)
    (scale : Scale E R d) (lower : D.pair.onReturn D.patch.2)
    (reg : D.cycle.Registered D.time E R) (tail : Tailed w s)
    (nonneg : 0 ≤ H) (cost : C.duration ≤ x-y+H) (room : 5000*(H+20*E) ≤ R)
include p scale lower reg tail nonneg cost room

theorem vertical {z : Site}
    (enc : Enclosed (C.border (Skips.empty f C.lo C.hi) true) z) :
    -(H+20*E) ≤ (D.cycle.roofMap D.time E R z).2 ∧
    (D.cycle.roofMap D.time E R z).2 < 5*E := by
  apply enc.heights _ (normal_step _).1 reg.up
  intro t ht
  rw [Chord.border,Skips.uncut] at ht
  obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
  rcases mem_union.mp hj with m|m
  · have a := p.roof_bound scale lower reg m
    have := scale.minimum
    unfold RoofData.locate at a
    rw [abs_lt] at a
    omega
  exact p.floor_bound scale lower reg tail cost room m

theorem insert_band {j : Idx w} (u : C.hi < j) (v : j < D.pair.a.2) :
    -(H+20*E) ≤ (D.locate E R j).2 ∧ (D.locate E R j).2 < 5*E :=
  p.vertical scale lower reg tail nonneg cost room (C.earlier _ tail u v)

theorem disk_band (B : ContactPair f) (u : C.hi < B.a.1) (v : B.last < D.pair.a.2)
    {z : Site} (h : z ∈ B.circuit.disk) :
    -(H+20*E) ≤ (D.cycle.roofMap D.time E R z).2 ∧
    (D.cycle.roofMap D.time E R z).2 < 5*E :=
  p.vertical scale lower reg tail nonneg cost room (C.earlier_unit _ tail B u v h)

end Placed
end TriAPX
