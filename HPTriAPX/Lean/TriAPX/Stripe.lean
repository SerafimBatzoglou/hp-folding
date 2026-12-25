module
public import TriAPX.Plan

/-! A row of the insert specified entirely by the word. The same formula
for nominal travel time handles both orientations. -/
@[expose] public section
namespace TriAPX
open Finset
variable {w : Word} {P : Plan w} {f : Fold w} {D : RoofData f}

def nominalTime {n : ℕ} (item : Fin n → LocalUnit w) (width : ℤ) (a b : Idx w) : ℤ :=
  |(b.val : ℤ)-a.val| -
    ∑ i ∈ univ.filter (fun i => min a b ≤ (item i).lo ∧ (item i).hi ≤ max a b),
      (((item i).hi.val : ℤ)-(item i).lo.val-width)

structure Stripe (P : Plan w) where
  ix : ℕ
  iy : ℕ
  ixLt : ix < P.W.n
  iyLt : iy < P.V.n
  n : ℕ
  item : Fin n → LocalUnit w
  sized : ∀ i, (item i).Sized P.e P.m
  order : ∀ i j, i < j → (item i).hi < (item j).lo
  inside : ∀ x ∈ block w (P.W.copy ix), ∀ y ∈ block w (P.V.copy iy), ∀ i,
    min x y ≤ (item i).lo ∧ (item i).hi ≤ max x y
  zone : ∀ i, P.zone (item i)
  cells : ℤ
  lift : ℤ
  width : ℤ
  sizes : RowScale P.E P.R P.M P.m P.T P.q cells lift P.e
  localWidth : 0 ≤ width ∧ width ≤ P.e
  count : n ≤ 49
  length : ∀ x ∈ block w (P.W.copy ix), ∀ y ∈ block w (P.V.copy iy),
    nominalTime item width y x ≤ P.W.x ix-P.V.x iy+6*P.M+overhead P.q P.T cells lift P.e

namespace Stripe
variable (S : Stripe P)

def Short := ∀ x ∈ block w (P.W.copy S.ix), ∀ y ∈ block w (P.V.copy S.iy),
  nominalTime S.item S.width y x ≤
    P.W.x S.ix-P.V.x S.iy+2*P.M+overhead P.q P.T S.cells S.lift P.e

def entry (x y : Idx w) (i : Fin S.n) := if y < x then (S.item i).lo else (S.item i).hi

def Due (i : Fin S.n) (c u : ℤ) :=
  ∀ x ∈ block w (P.W.copy S.ix), ∀ y ∈ block w (P.V.copy S.iy),
    |100000*(nominalTime S.item S.width y (S.entry x y i) - (c-P.V.x S.iy) - 2*P.M)-u|
      ≤ 100000*overhead P.q P.T S.cells S.lift P.e

structure Intact (f : Fold w) : Prop where
  right : S.ix ∉ P.W.bad f
  left : S.iy ∉ P.V.bad f
  good : ∀ i, (S.item i).good f

structure Active (C : Chord D.pair) : Prop where
  scene : P.Scene D
  intact : S.Intact f
  first : C.x.2 ∈ block w (P.W.copy S.ix)
  second : C.y.1 ∈ block w (P.V.copy S.iy)
  placed : Placed D C P.E P.R (P.W.x S.ix) (P.V.x S.iy)

theorem activate (h : P.Scene D) (g : S.Intact f) : ∃ C : Chord D.pair, S.Active (D := D) C := by
  obtain ⟨a,ha⟩ := (P.W.chosen_iff S.ixLt).mp g.right
  obtain ⟨b,hb⟩ := (P.V.chosen_iff S.iyLt).mp g.left
  obtain ⟨C,rfl,rfl,p⟩ := Wall.chord h.frame.lower P.floor.front P.floor.rear
    (P.front.fits h.frame) (P.rear.fits h.frame) S.ixLt S.iyLt ha hb
  have t := (P.W.link_info (Wall.chosen_mem ha)).2.2.1
  have u := (P.V.link_info (Wall.chosen_mem hb)).2.2.1
  simp only [Wall.innerEnd,P.floor.front,P.floor.rear,ite_true,Bool.false_eq_true,ite_false] at t u
  exact ⟨C,h,g,t,u,p⟩

namespace Active
variable {S} {C : Chord D.pair} (a : S.Active (D := D) C)

def tests : RowTests C P.e P.m where
  n := S.n
  item := S.item
  sized := S.sized
  cap := P.cap
  good := a.intact.good
  inside := S.inside _ a.first _ a.second
  order := S.order

def table : Timetable (D := D) a.tests P.E P.R P.M (P.W.x S.ix) (P.V.x S.iy) where
  T := P.T
  q := P.q
  cells := S.cells
  lift := S.lift
  width := S.width
  sizes := S.sizes
  localWidth := S.localWidth
  count := S.count
  placement := a.placed
  lower := a.scene.frame.lower
  reg := a.scene.frame.map
  scale := P.scale
  length := S.length _ a.first _ a.second

def journey := a.table.journey P.tail

theorem short (h : S.Short) : a.journey.row.Short :=
  a.table.short P.tail (h _ a.first _ a.second)

theorem scheduled {i : Fin S.n} {c u : ℤ} (h : S.Due i c u) :
    a.journey.due (a.tests.entry i) c u :=
  a.table.scheduled P.tail (i := i) (h _ a.first _ a.second)

theorem band (i : Fin S.n) :
    ∀ z ∈ (a.tests.unit i).circuit.disk, inBand P.M P.m (D.chart P.E P.R z).2 :=
  a.scene.band (S.zone i) (S.sized i) (a.tests.captured P.tail i)

end Active
end Stripe
end TriAPX
