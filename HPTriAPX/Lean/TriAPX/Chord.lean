module
public import TriAPX.Skips

/-! Two actual contacts between opposite walls and the middle
interval of an interleaved frame. Either insert order is allowed. -/
@[expose] public section
namespace TriAPX
open Finset

structure Chord {w : Word} {f : Fold w} (P : ContactPair f) where
  x : Edge w
  y : Edge w
  hx : x ∈ f.contacts
  hy : y ∈ f.contacts
  front : P.a.1 < x.1 ∧ x.1 < P.b.1
  rear : P.a.2 < y.2 ∧ y.2 ≤ P.b.2
  first : P.b.1 < x.2 ∧ x.2 < P.a.2
  second : P.b.1 < y.1 ∧ y.1 < P.a.2

namespace Chord
variable {w : Word} {f : Fold w} {P : ContactPair f} (C : Chord P)

def lo := min C.x.2 C.y.1
def hi := max C.x.2 C.y.1

theorem inside : P.b.1 < C.lo ∧ C.lo ≤ C.hi ∧ C.hi < P.a.2 :=
  ⟨lt_min C.first.1 C.second.1,min_le_max,max_lt C.first.2 C.second.2⟩

include C in
theorem crossing : P.a.2 < P.b.2 := lt_of_lt_of_le C.rear.1 C.rear.2

def walls (top : Bool) : Finset (Idx w) :=
  if top then Icc P.a.1 C.x.1 ∪ Icc P.a.2 C.y.2
  else Icc C.x.1 P.b.1 ∪ Icc C.y.2 P.b.2

def frame (_C : Chord P) (top : Bool) := if top then P.a else P.b

theorem closed (top : Bool) : C.frame top ∈ f.contacts := by
  unfold frame
  split
  · exact P.ha
  exact P.hb

theorem covers (top : Bool) {j : Idx w} (l : C.x.1 < j) (r : j < C.y.2)
    (off : j ∉ C.walls top) : (C.frame top).1 < j ∧ j < (C.frame top).2 := by
  have := C.front
  have := C.rear
  cases top <;> simp only [walls,frame,Bool.false_eq_true,ite_false,ite_true,mem_union,
    mem_Icc,Fin.le_def,Fin.lt_def] at * <;> omega

theorem away (top : Bool) {j : Idx w} (off : j ∉ C.walls top)
    (side : j ≤ C.x.1 ∨ C.y.2 ≤ j) : j < (C.frame top).1 ∨ (C.frame top).2 < j := by
  have := C.front
  have := C.rear
  cases top <;> simp only [walls,frame,Bool.false_eq_true,ite_false,ite_true,mem_union,
    mem_Icc,Fin.le_def,Fin.lt_def] at * <;> omega

variable (K : Skips f C.lo C.hi) (top : Bool)

def border := (C.walls top ∪ K.keep).image f.pos

def adjust (v : ℤ) := if C.x.2 < C.y.1 then v else -v

def field : FaceField := fun z i =>
  f.potential (C.frame top) z i - f.potential C.x z i - f.potential C.y z i -
    C.adjust (K.correction z i)

theorem travel (z : Site) (i : Ray) :
    C.field K top z i = C.field K top (move z i) (before (opp i)) := by
  unfold field
  rw [f.travels _ z i,f.travels _ z i,f.travels _ z i,K.travel z i]

theorem jumps (z : Site) (i : Ray) :
    jumpAt (C.field K top) z i =
    jumpAt (f.potential (C.frame top)) z i -
    jumpAt (f.potential C.x) z i - jumpAt (f.potential C.y) z i -
    C.adjust (jumpAt K.correction z i) := by
  unfold jumpAt field adjust
  split <;> omega

end Chord
end TriAPX
