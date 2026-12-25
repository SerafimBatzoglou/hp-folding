module
public import TriAPX.Margins

/-! Static hypotheses on a spelled word shared by all levels of the decoder.
The placements here quantify only over indices. No embedding is supplied. -/
@[expose] public section
namespace TriAPX
open Finset
variable {w : Word} {k : ℕ} {E R : ℤ} {f : Fold w}

structure Wall.Located (W : Wall w) (U : Roof w k) (E R : ℤ) : Prop where
  zone : ∀ i < W.n, target R (W.x i)
  spaced : ∀ i < W.n, ∀ j < W.n, i ≠ j → 200*E ≤ |W.x i-W.x j|
  timed : ∀ i < W.n, ∀ j ∈ block w (W.wall i), ∀ a a' b z : Idx w,
    (U.unit 2).A.front.contains a.val → (U.unit 2).A.rear.contains a'.val →
    (U.unit 2).B.front.contains b.val → U.patch.rear.contains z.val →
    if W.front then a < j ∧ j < b ∧ near ((z.val : ℤ)-a'.val+1+(j.val-a.val : ℤ)) (W.x i) (5*E)
    else a' < j ∧ j ≤ z ∧ near ((z.val : ℤ)-j.val) (W.x i) (5*E)
  inner : ∀ i < W.n, ∀ j ∈ block w (W.copy i),
    (U.unit 2).B.front.hi < j.val ∧ j.val < (U.unit 2).A.rear.lo

theorem Wall.Located.fits {W : Wall w} {U : Roof w k} {D : RoofData f}
    (h : W.Located U E R) (r : U.Recovered D E R) : W.Fits D E R := by
  have t := r.selected 2
  refine ⟨h.zone,h.spaced,fun i a j b => h.timed i a j b _ _ _ _
    t.first.first t.first.second t.second.first r.patch.second,?_⟩
  intro i hi j hj
  obtain ⟨l,u⟩ := h.inner i hi j hj
  exact ⟨Fin.lt_def.mpr (lt_of_le_of_lt t.second.first.2 l),
    Fin.lt_def.mpr (lt_of_lt_of_le u t.first.second.1)⟩

structure Plan (w : Word) where
  total : ℕ
  k : ℕ
  s : ℕ
  E : ℤ
  R : ℤ
  M : ℤ
  m : ℤ
  T : ℤ
  q : ℤ
  e : ℤ
  cap : Isolated w
  odd : OddBlocks w
  tail : Tailed w s
  U : Roof w k
  W : Wall w
  V : Wall w
  floor : Floor W V total M T q
  sz : U.Sized E R
  sizes : FloorScale E R M m T q
  small : 10^5 * ceilRoot (e*M) < T
  guards : 200*total ≤ k
  front : W.Located U E R
  rear : V.Located U E R

namespace Plan
variable (P : Plan w) {D : RoofData f}

def zone (u : LocalUnit w) :=
  P.floor.start ≤ u.lo.val ∧ u.hi.val < (P.U.unit 2).slit

structure Scene (D : RoofData f) : Prop where
  frame : P.U.Recovered D P.E P.R
  height : ∀ B : ContactPair f, P.floor.start ≤ B.a.1.val →
    B.last.val < (P.U.unit 2).slit → ∀ z ∈ B.circuit.disk, inBand P.M P.m (D.chart P.E P.R z).2

theorem fits (D : RoofData f) (r : P.U.Recovered D P.E P.R) :
    P.W.Fits D P.E P.R ∧ P.V.Fits D P.E P.R :=
  ⟨P.front.fits r,P.rear.fits r⟩

theorem scene (got : P.U.recover P.cap P.odd P.tail f = some D) (cost : deficit f < 2*P.total) :
    P.Scene D := by
  obtain ⟨D',got',r,_,height⟩ := P.floor.protect P.U P.cap P.odd P.tail
    P.sz P.sizes P.guards cost P.fits
  rw [got] at got'
  obtain rfl := Option.some.inj got'
  exact ⟨r,height⟩

theorem scale : Scale P.E P.R (ceilRoot (P.E*P.R)) :=
  Scale.of_size (P.sz.unit 2).minimum (P.sz.unit 2).large

variable {P} (h : P.Scene D) {u : LocalUnit w} {B : ContactPair f}
include h

theorem Scene.upper (z : P.zone u) : u.hi < D.pair.a.2 :=
  Fin.lt_def.mpr (z.2.trans_le ((h.frame.selected 2).ends.2.2.1.trans (min_le_left _ _)))

theorem Scene.band {r : ℤ} (z : P.zone u) (sz : u.Sized P.e r) (b : u.Captured B) :
    ∀ x ∈ B.circuit.disk, inBand P.M P.m (D.chart P.E P.R x).2 := by
  have t := b.limits sz
  apply h.height B (z.1.trans (Fin.le_def.mp t.1))
  rw [b.right P.cap]
  exact lt_of_le_of_lt (Fin.le_def.mp t.2.1) z.2

end Plan
end TriAPX
