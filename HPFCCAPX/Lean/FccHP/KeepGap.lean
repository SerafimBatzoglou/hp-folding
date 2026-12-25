module

public import FccHP.KeepDevice

/-! A protected suffix of the left half-tape cannot be observed by a run shorter than the separating gap. -/
@[expose] public section
namespace FccHP.Keep
open Turing TM0 NPComplete.CookLevin
open NPComplete.CookLevin.TM2to1 (StepsTo stepsTo_zero stepsTo_cons stepsTo_trans stepsTo_cons_inv)
open Source (Device Symbol Config)
open Format (Data)
variable {D : Device} {i j n k m t : ℕ} {u v a : Data}

def Gap (l : Data) (n : ℕ) (x y : Tape Symbol) :=
  x.head = y.head ∧ x.right = y.right ∧
    ∃ w : List Symbol, w.length = n ∧ x.left = ListBlank.mk w ∧
      y.left = ListBlank.mk (w ++ tapeSymbols l)

variable {x y : Tape Symbol}

theorem Gap.write (h : Gap u n x y) (b : Symbol) : Gap u n (x.write b) (y.write b) :=
  ⟨rfl,h.2⟩

theorem Gap.right (h : Gap u n x y) : Gap u (n+1) (x.move .right) (y.move .right) := by
  obtain ⟨a,b,w,r,e,f⟩ := h
  refine ⟨?_,?_,x.head::w,by simp [r],?_,?_⟩ <;>
    simp [Tape.move,a,b,e,f,ListBlank.cons_mk]

theorem Gap.left (h : Gap u n x y) (p : 0 < n) :
    Gap u (n-1) (x.move .left) (y.move .left) := by
  obtain ⟨a,b,w,r,e,f⟩ := h
  cases w with
  | nil => simp at r; omega
  | cons c w =>
    refine ⟨?_,?_,w,by simp [← r],?_,?_⟩ <;>
      simp [Tape.move,a,b,e,f,ListBlank.tail_mk,ListBlank.head_mk]

def buffered (l : Data) (n : ℕ) (a : Data) :=
  Tape.mk' (ListBlank.mk (List.replicate n (none : Symbol) ++ tapeSymbols l))
    (ListBlank.mk (tapeSymbols a ++ [none]))

theorem blank (n : ℕ) :
    ListBlank.mk ([] : List Symbol) = ListBlank.mk (List.replicate n none) := by
  apply Quotient.sound'
  exact Or.inl ⟨n,by simp [default]⟩

theorem enter (l a : Data) (n : ℕ) :
    Gap l n (dropTape [] a) (buffered l n a) :=
  ⟨rfl,rfl,_,List.length_replicate,blank _,rfl⟩

theorem all_blank (w : List Symbol)
    (h : ListBlank.mk ([] : List Symbol) = ListBlank.mk w) : w = List.replicate w.length none := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    have e : none = b := congrArg ListBlank.head h
    have z : ListBlank.mk ([] : List Symbol) = ListBlank.mk w := congrArg ListBlank.tail h
    rw [List.length_cons,List.replicate_succ,← e]
    exact congrArg (none :: ·) (ih z)

theorem leave (h : Gap u n (dropTape [] a) y) : y = buffered u n a := by
  obtain ⟨p,q,w,r,e,f⟩ := h
  have g := all_blank w e
  rw [r] at g
  rw [g] at f
  cases y
  simp only [dropTape,buffered,Tape.mk',tapeSymbols] at p q f ⊢
  rw [← p,f,← q]
end FccHP.Keep
