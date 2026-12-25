module

public import SquareHP.FrameOrder

/-! A labelled inventory specifies radii and extracts all sections from
    center positions. No geometric witnesses are inputs to these maps. -/
@[expose] public section
namespace SquareHP.Strip

structure Inventory (ι : Type) where
  F : Finset ι
  T : Finset ι
  C : Finset ι
  x : ι → ι
  y : ι → ι
  z : ι → ι
  code : ι → ℤ
  Z : ℤ
  L : ℤ
  a : ℤ

namespace Inventory
variable {ι : Type} [LinearOrder ι] (B : Inventory ι)

def I := B.F ∪ (B.T ∪ B.C)
def triple (k : ι) := ({B.x k,B.y k,B.z k} : Finset ι)
def len (i : ι) : ℕ := if i ∈ B.F then 10 else if i ∈ B.T then 5 else 30
def rad (i : ι) : ℕ → ℤ :=
  if i ∈ B.F then frameRad B.Z (B.code (B.x i)) (B.code (B.y i)) (B.code (B.z i))
  else if i ∈ B.T then tokenRad B.Z B.L (B.code i) else coverRad B.Z
def width (i : ι) := frameWidth B.Z (B.code (B.x i)) (B.code (B.y i)) (B.code (B.z i))
def total := ∑ i ∈ B.F, B.width i
def Q := B.total+4000*B.Z

structure Ordered (e : ℤ) : Prop where
  scale : Units B.Z B.L B.a e
  apart : Disjoint (B.T ∪ B.C) B.F
  types : Disjoint B.T B.C
  entry : ∀ i ∈ B.T, Label B.Z (B.code i)
  distinct : ∀ i ∈ B.T, ∀ j ∈ B.T, B.code i = B.code j → i = j
  spacing : ∀ i ∈ B.T, ∀ j ∈ B.T, B.code i = B.code j ∨
    B.code i+100*B.L ≤ B.code j ∨ B.code j+100*B.L ≤ B.code i
  members : ∀ k ∈ B.F, B.x k ∈ B.T ∧ B.y k ∈ B.T ∧ B.z k ∈ B.T
  separate : ∀ k ∈ B.F, B.x k ≠ B.y k ∧ B.x k ≠ B.z k ∧ B.y k ≠ B.z k

variable (p : ι → ℕ → Site) (v : ι → Site)

def track (i : ι) : Track :=
  ⟨B.Z,B.code (B.x i),B.code (B.y i),B.code (B.z i),p i,v i⟩

def span (i : ι) :=
  if i ∈ B.F then (B.track p v i).span
  else if i ∈ B.T then tokenSpan B.Z B.L (B.code i) (p i) (v i)
  else coverSpan B.Z (p i) (v i)

def well (k i : ι) :=
  if i = B.x k then (B.track p v k).first else
  if i = B.y k then (B.track p v k).second else (B.track p v k).third

def diagram (D : Finset ι) (e : ℤ) : Diagram ι where
  I := B.I
  F := B.F
  T := B.T
  C := B.C
  D := D
  n := B.len
  rad := B.rad
  pos := p
  axis := v
  Q := B.Q
  Z := B.Z
  e := e
  a := B.a
  L := B.L
  code := B.code
  triple := B.triple
  width := B.width
  span := B.span p v
  tip i := tokenTip B.Z B.L (B.code i) (p i) (v i)
  core k := (B.track p v k).core
  endBar k := (B.track p v k).endBar
  divider k := (B.track p v k).divider
  well := B.well p v

end Inventory
end SquareHP.Strip
