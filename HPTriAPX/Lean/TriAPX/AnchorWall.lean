module
public import TriAPX.AnchorHost

/-! Build the Wall objects used by the synchronized decoder. Repeated
labels are allowed within one list and are excluded from the other. -/
@[expose] public section
namespace TriAPX.Patch.Anchors.Insert.Located
open Slots
variable {k : ℕ} {S : GuardScale k} {A : Anchors S} {I : A.Insert}
  {α : Type} [Fintype α] {B : Triples α} (V : I.Located B) (f : Bool)

def atIndex (t : Bool) (i : ℕ) :=
  if h : i < A.n f then V.J.mark (⟨f,⟨i,h⟩⟩,t) else V.J.lo

theorem at_eq (t : Bool) (i : ℕ) (h : i < A.n f) :
    V.atIndex f t i = V.J.mark (⟨f,⟨i,h⟩⟩,t) := dite_eq_left h

theorem reserve (i : ℕ) (h : i < A.n f) (m : Idx B.word) (mk : m ∈ markers B.word)
    (eq : (block B.word (V.atIndex f true i)).card = (block B.word m).card) :
    (∃ j < A.n f, V.atIndex f true j = m) ∨ (∃ j < A.n f, V.atIndex f false j = m) := by
  rw [V.at_eq f true i h] at eq
  let a : A.Key := ⟨f,⟨i,h⟩⟩
  obtain ⟨z,rfl,g⟩ := (B.matching (a := V.J.key (a,true)) mk).mp eq
  rw [V.J.tag] at g
  obtain ⟨b,t,rfl⟩ := V.only z a g.symm
  rw [V.J.tag] at g
  have r : f = b.1 := A.privateSide a b g
  rcases b with ⟨c,j⟩
  change f = c at r
  subst c
  cases t
  · exact .inr ⟨j,j.isLt,V.at_eq f false j j.isLt⟩
  exact .inl ⟨j,j.isLt,V.at_eq f true j j.isLt⟩

theorem mark_lt {a b : A.Key × Bool} (h : I.text.pos a < I.text.pos b) :
    (V.J.mark a).val < (V.J.mark b).val := by
  have t := V.J.earlier V.forward h
  rw [Triples.Insert.mark,Triples.Insert.mark,B.mark_val,B.mark_val]
  unfold Triples.firstH at t
  omega

def wall : Wall B.word where
  front := f
  n := A.n f
  base := alphabet f
  wall := V.atIndex f true
  copy := V.atIndex f false
  x := A.x f
  marked i h := by rw [V.at_eq f true i h]; exact V.J.marker _
  copied i h := by rw [V.at_eq f false i h]; exact V.J.marker _
  rising i u j v lt := by
    rw [V.at_eq f true i u,V.at_eq f true j v]
    apply V.mark_lt
    have g := A.ordered_on I.data.s f ⟨i,u⟩ ⟨j,v⟩ lt
    change A.start I.data.s ⟨f,⟨i,u⟩⟩ < A.start I.data.s ⟨f,⟨j,v⟩⟩
    unfold last at g
    omega
  falling i u j v lt := by
    rw [V.at_eq f false i u,V.at_eq f false j v]
    apply V.mark_lt
    have g := I.reverse_order (I.order f ⟨i,u⟩ ⟨j,v⟩ lt)
    change I.inner ⟨f,⟨j,v⟩⟩ < I.inner ⟨f,⟨i,u⟩⟩
    unfold edge at g
    omega
  label i h := by rw [V.at_eq f true i h,V.J.size]; rfl
  duplicate i h := by rw [V.at_eq f false i h,V.J.size]; rfl
  reserved := V.reserve f

end TriAPX.Patch.Anchors.Insert.Located
