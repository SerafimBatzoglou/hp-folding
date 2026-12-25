module

public import SquareFold.ReplayPayment
public import SquareFold.ReplaySchedule

/-! One nonempty block consists of a switch and zero or more
short or long continuations. Match exactly the shorter gap list. -/
@[expose] public section
namespace SquareFold.Replay
open SquareHP SquareFold.Units

def backEvent (p : Bool × Bool) := Event.back p.1 p.2

def blockCost (marked : Bool) (h : ℕ) : ℤ :=
  if h = 0 then 0 else 2*(h:ℤ) + if marked then -1 else 2

theorem insertion_eq {w : Word} (rev : Bool) (s t : Finset (Idx w)) (p : ℤ × ℤ)
    (marked : Bool) :
    insertion rev s t (if marked then -1 else 2) p =
      blockCost marked (min (outY rev s t p.1) (outX rev s t p.2)) := by
  unfold insertion blockCost live
  dsimp only
  split_ifs <;> simp_all <;> omega

variable {es : List Event} {fs : List Feed} {m : ℕ} {H : ℤ} {marked : Bool}

theorem moreBack (h : Schedule marked es fs m H) (mode : m = 1 ∨ m = 2)
    (zs : List (Bool × Bool)) :
    ∃ fs' m', Schedule marked (zs.map backEvent ++ es) fs' m' (2*(zs.length:ℤ)+H) ∧
      (m' = 1 ∨ m' = 2) := by
  induction zs with
  | nil => exact ⟨fs,m,by simpa using h,mode⟩
  | cons z zs ih =>
    obtain ⟨g,k,s,alt⟩ := ih
    have ok : admissible marked k (backEvent z) := ⟨by omega,trivial⟩
    have a := s.step ok
    have e : crossed k = true := by rcases alt with rfl|rfl <;> rfl
    have v : dues marked k (backEvent z) = 2 := by simp [backEvent,dues,e]
    have q : (translate marked k (backEvent z)).mode = 2 := by
      simp [backEvent,translate,backFeed,e]
    rw [q,v] at a
    refine ⟨translate marked k (backEvent z) :: g,2,?_,Or.inr rfl⟩
    rw [List.map_cons,List.cons_append,List.length_cons,
      show 2*((↑(zs.length+1):ℤ))+H = 2+(2*(zs.length:ℤ)+H) by omega]
    exact a

theorem addBlock (h : Schedule marked es fs m H) (mode : m = 0 ∨ m = 3)
    (z : Bool × Bool) (zs : List (Bool × Bool)) :
    ∃ fs' m', Schedule marked (zs.map backEvent ++ backEvent z :: es) fs' m'
      (blockCost marked (zs.length+1) + H) ∧ (m' = 1 ∨ m' = 2) := by
  have ok : admissible marked m (backEvent z) := ⟨by omega,trivial⟩
  have e : crossed m = false := by rcases mode with rfl|rfl <;> rfl
  have q : (translate marked m (backEvent z)).mode = 1 ∨
      (translate marked m (backEvent z)).mode = 2 := by
    simp [backEvent,translate,backFeed,e]
    exact em _
  have a := moreBack (h.step ok) q zs
  have eq : 2*(zs.length:ℤ) + (dues marked m (backEvent z) + H) =
      blockCost marked (zs.length+1) + H := by
    simp only [backEvent,dues,e,blockCost,Bool.false_eq_true,↓reduceIte]
    cases marked <;> simp <;> omega
  rwa [eq] at a

end SquareFold.Replay
