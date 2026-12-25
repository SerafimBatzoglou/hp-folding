module

public import SquareHP.WellIntervals

/-! Geometric input to the placement tests. The fields are dimensions,
    section coverage, and inventory facts, independent of the resulting
    home assignment. The two dividers are indexed in physical order. -/
@[expose] public section
namespace SquareHP.Strip
open Frames

structure Diagram (ι : Type) where
  I : Finset ι
  F : Finset ι
  T : Finset ι
  C : Finset ι
  D : Finset ι
  n : ι → ℕ
  rad : ι → ℕ → ℤ
  pos : ι → ℕ → Site
  axis : ι → Site
  Q : ℤ
  Z : ℤ
  e : ℤ
  a : ℤ
  L : ℤ
  code : ι → ℤ
  triple : ι → Finset ι
  width : ι → ℤ
  span : ι → Section
  tip : ι → Section
  core : ι → Section
  endBar : ι → Bool → Section
  divider : ι → Bool → Section
  well : ι → ι → Section

namespace Diagram
variable {ι : Type} [LinearOrder ι] (X : Diagram ι)

def Has (i : ι) (s : Section) := s.Covered (X.n i) (X.rad i) (X.pos i)

structure Bar (k : ι) (s : Section) (r : ℤ) : Prop where
  used : X.Has k s
  level : s.y = (X.span k).y
  size : r ≤ s.radius
  length : 2*r ≤ s.hi-s.lo

structure Shape (k : ι) : Prop where
  terminal : ∀ b, X.Bar k (X.endBar k b) (44*X.Z)
  left : (X.endBar k false).lo = (X.span k).lo
  right : (X.endBar k true).hi = (X.span k).hi
  start : (X.core k).lo = (X.endBar k false).hi
  stop : (X.core k).hi = (X.endBar k true).lo
  short : (X.core k).hi-(X.core k).lo ≤ 513*X.Z
  middle : ∀ b, X.Bar k (X.divider k b) (38*X.Z)
  within : (X.divider k false).Within (X.core k) 0
  order : ∃ x y z, X.triple k = {x,y,z} ∧ Section.Partition (X.core k)
    (X.well k x) (X.divider k false) (X.well k y) (X.divider k true) (X.well k z) X.a
  slot : ∀ j ∈ X.triple k, j ∈ X.T ∧ X.Has k (X.well k j) ∧
    (X.well k j).y = (X.span k).y ∧ (X.well k j).Within (X.core k) 0 ∧
    30*X.Z+X.code j ≤ (X.well k j).radius ∧
    (X.well k j).hi-(X.well k j).lo = 120*X.Z+4*X.code j

structure Token (i : ι) : Prop where
  size : 11*X.Z ≤ (X.span i).radius
  used : X.Has i (X.tip i)
  endWidth : 25*X.Z ≤ (X.tip i).hi-(X.tip i).lo
  endSize : 25*X.Z ≤ 2*(X.tip i).radius
  within : (X.tip i).Within (X.span i) 0
  length : (X.span i).hi-(X.span i).lo = 120*X.Z+4*X.code i-4*X.L
  radius : 26*X.Z-X.code i-2*X.L ≤ 2*(X.tip i).radius

structure Valid : Prop where
  packed : Packing X.I X.D X.n X.rad X.pos X.axis X.Q X.Z X.e
  frames : Frames X.F X.I X.D X.span X.width X.n X.rad X.pos X.Q X.Z X.e
  smalls : SmallPieces (X.T ∪ X.C) X.I X.D X.span X.n X.rad X.pos X.Q X.Z X.e
  pos : 0 ≤ X.e
  small : 7*X.e < 2*X.Z
  large : 120*X.e < X.a
  trim : X.a ≤ X.L
  tiny : X.a ≤ X.Z
  apart : Disjoint (X.T ∪ X.C) X.F
  types : Disjoint X.T X.C
  distinct : ∀ i ∈ X.T, ∀ j ∈ X.T, X.code i = X.code j → i = j
  spacing : ∀ i ∈ X.T, ∀ j ∈ X.T, X.code i = X.code j ∨
    X.code i+100*X.L ≤ X.code j ∨ X.code j+100*X.L ≤ X.code i
  nonneg : ∀ i ∈ X.T, 0 ≤ X.code i
  three : ∀ k ∈ X.F, (X.triple k).card = 3
  shape : ∀ k ∈ X.F, k ∉ X.D → X.Shape k
  token : ∀ i ∈ X.T, i ∉ X.D → X.Token i
  cover : ∀ i ∈ X.C, i ∉ X.D → 510*X.Z ≤ (X.span i).hi-(X.span i).lo

end Diagram
end SquareHP.Strip
