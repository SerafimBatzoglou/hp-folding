module

public import SquareHP.ReadChart

/-! The unknown corner and shift cancel when the coordinates are based
    at the first middle anchor in word order. -/
@[expose] public section
namespace SquareHP.Wall

def target (S Z l : ℤ) (r : Bool) (p : Site) : Site :=
  (if r then S-(p.1+l) else p.1+l,p.2-25*Z)

theorem Chart.relative (A : Chart) (S Z l : ℤ) (r : Bool) (x p : Site) :
    (A.faceForward r).map x - (A.faceForward r).map p =
      target S Z l r (A.map x) - target S Z l r (A.map p) := by
  rw [A.forward_map,A.forward_map]
  cases r <;> simp [target,inward,Prod.ext_iff]
  omega

variable {S Z d l : ℤ} {r : Bool} {A : Chart} {p q u : Site}

structure Markers (S Z d l : ℤ) (r : Bool) (A : Chart) (p q u : Site) : Prop where
  first : supDist (target S Z l r (A.map p)) (900*Z,0) ≤ 100*d
  last : supDist (target S Z l r (A.map q)) (S-900*Z,0) ≤ 100*d
  top : supDist (target S Z l r (A.map u)) (900*Z,100*Z) ≤ 100*d

namespace Markers
variable (M : Markers S Z d l r A p q u) (K : Scale S Z d l)
include M K

theorem read : Chart.read p q u = { A.faceForward r with origin := p } := by
  have a := M.first
  have b := M.last
  have c := M.top
  have h := A.relative S Z l r q p
  have g := A.relative S Z l r u p
  have := K.positive
  have := K.small
  have := K.size
  simp only [supDist,max_le_iff] at a b c
  simp only [Prod.ext_iff,Prod.fst_sub,Prod.snd_sub] at h g
  apply Chart.read_eq
  · rw [max_lt_iff]
    omega
  omega

theorem error (x : Site) :
    supDist ((Chart.read p q u).locate Z x) (target S Z l r (A.map x)) ≤ 100*d := by
  have a := M.first
  have h := A.relative S Z l r x p
  rw [M.read K,Chart.locate,Chart.rebase]
  simp only [Prod.ext_iff,Prod.fst_sub,Prod.snd_sub] at h
  simp only [supDist,max_le_iff] at a ⊢
  omega

end Markers
end SquareHP.Wall

namespace SquareHP.Rails.Size.Plan
open Wall

def reader (P : Plan) (f : Fold P.word) : Chart :=
  Chart.read (P.origin f 4 1) (P.origin f 4 2) (P.origin f 16 1)

def center (P : Plan) (f : Fold P.word) (j : ℕ) : Site :=
  (P.reader f).locate P.Z (P.origin f 10 j)

namespace Confinement
variable {P : Plan} {f : Fold P.word} {low : 672*(P.size.ceiling-f.score) < P.size.mobile}
  {x y : P.program.Entry f} {U : P.program.Brackets f x y}
  {A : Chart} {r : Bool} {l : ℤ} (C : P.Confinement f low U A r l)
include C

theorem markers : Markers P.S P.Z P.wallMargin l r A
    (P.origin f 4 1) (P.origin f 4 2) (P.origin f 16 1) := by
  have a := C.lower 1 (.inl rfl)
  have b := C.lower 2 (.inr rfl)
  have c := C.upper 1 (.inl rfl)
  have e := C.upper 2 (.inr rfl)
  cases r <;> constructor <;>
    simp [supDist,max_le_iff,target,atStation,Wall.index] at a b c e ⊢ <;> omega

theorem located (j : ℕ) :
    supDist (P.center f j) (target P.S P.Z l r (A.map (P.origin f 10 j))) ≤
      100*P.wallMargin :=
  C.markers.error C.scale _

end Confinement
end SquareHP.Rails.Size.Plan
