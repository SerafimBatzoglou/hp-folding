module
public import TriAPX.AnchorClock

/-! Locate the full extent of every anchor triple on X and Y1.
The insert lies strictly between all right and all left wall visits. -/
@[expose] public section
namespace TriAPX.Patch.Anchors
open Slots
variable {k : ℕ} {S : GuardScale k} (A : Anchors S) (s : ℕ)

def start (a : A.Key) := (A.time s a.1 a.2).toNat+1
def last (a : A.Key) := A.start s a+4*A.tag a+6

theorem times (M : Schedule k) : M.b ≤ M.s ∧ M.pr ≤ M.s ∧ M.ar ≤ M.finish 0 true :=
  ⟨(Nat.le_add_right _ _).trans (M.room 1 false),
    (Nat.le_add_right _ _).trans (M.room 2 true),Nat.le_add_right _ _⟩

theorem time_bounds (a : A.Key) :
    0 ≤ A.time s a.1 a.2 ∧
    A.time s a.1 a.2 + 2*A.width a.1 a.2 ≤ (A.schedule s).s := by
  have := times (A.schedule s)
  rcases a with ⟨f,i⟩
  cases f
  · have := A.bounds_left s i.isLt
    simp only
    omega
  have := A.bounds_right s i.isLt
  simp only
  omega

theorem window (a : A.Key) :
    (A.start s a : ℤ) = A.time s a.1 a.2+1 ∧
    (A.last s a : ℤ) = A.time s a.1 a.2+2*A.width a.1 a.2-1 := by
  have := A.time_bounds s a
  unfold last start tag width
  omega

theorem right_edge (i : Fin (A.n true)) :
    (A.schedule s).finish 0 false+2 ≤ A.start s ⟨true,i⟩ ∧
    A.last s ⟨true,i⟩+2 ≤ (A.schedule s).b := by
  have := A.bounds_right s i.isLt
  have u := A.window s ⟨true,i⟩
  simp only at u
  omega

theorem left_edge (i : Fin (A.n false)) :
    (A.schedule s).finish 0 true+2 ≤ A.start s ⟨false,i⟩ ∧
    A.last s ⟨false,i⟩+2 ≤ (A.schedule s).pr := by
  have := A.bounds_left s i.isLt
  have u := A.window s ⟨false,i⟩
  simp only at u
  omega

theorem outside (a : A.Key) :
    A.last s a+2 ≤ (A.schedule s).b ∨ (A.schedule s).ar+2 ≤ A.start s a := by
  rcases a with ⟨f,i⟩
  cases f
  · have t := (times (A.schedule s)).2.2
    have := (A.left_edge s i).1
    right
    omega
  exact .inl (A.right_edge s i).2

theorem ordered_on (f : Bool) (i j : Fin (A.n f)) (lt : i < j) :
    A.last s ⟨f,i⟩+3 ≤ A.start s ⟨f,j⟩ := by
  have g := A.ordered s f (show i.val < j.val from lt) j.isLt
  have e := (A.window s ⟨f,i⟩).2
  have u := (A.window s ⟨f,j⟩).1
  simp only at e u
  omega

theorem apart (a b : A.Key) (ne : a ≠ b) :
    A.last s a+3 ≤ A.start s b ∨ A.last s b+3 ≤ A.start s a := by
  have e (i : Fin (A.n true)) (j : Fin (A.n false)) :
      A.last s ⟨true,i⟩+3 ≤ A.start s ⟨false,j⟩ := by
    have t := (times (A.schedule s)).2.2
    have := (A.schedule s).mid
    have := A.right_edge s i
    have := A.left_edge s j
    omega
  rcases a with ⟨f,i⟩
  rcases b with ⟨g,j⟩
  by_cases h : f = g
  · subst g
    rcases lt_or_gt_of_ne (show i ≠ j by rintro rfl; exact ne rfl) with u|u
    · exact .inl (A.ordered_on s f i j u)
    exact .inr (A.ordered_on s f j i u)
  cases f <;> cases g <;> first | contradiction | exact .inl (e i j) | exact .inr (e j i)

end TriAPX.Patch.Anchors
