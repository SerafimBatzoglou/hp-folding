module
public import TriAPX.AnchorList

/-! The right wall is read in order of increasing abscissa. On the
left wall the first socket is the right endpoint of its strip. -/
@[expose] public section
namespace TriAPX.Patch.Anchors
open Slots
variable {k : ℕ} {S : GuardScale k} (A : Anchors S) (s : ℕ)

def schedule := (A.timing s).clock

def time (f : Bool) (i : ℕ) : ℤ :=
  (if f then
     ((A.schedule s).finish 0 false : ℤ) + (10+S.K) + (A.x f i - (A.W.m+w 0 k))
   else
     ((A.schedule s).finish 0 true : ℤ) + (S.K-1) + (A.W.m - A.x f i)) + A.delay f i

theorem outward :
    ((A.schedule s).b : ℤ) - (A.schedule s).finish 0 false =
      10+S.K + (S.R-(A.W.m+w 0 k)+A.total true) + 2*S.R + (S.K-1) :=
  ((A.timing s).gap.read k).2.2.1

theorem returning :
    ((A.schedule s).pr : ℤ) - (A.schedule s).finish 0 true =
      (S.K-1)+(A.W.m-w 2 k+A.total false)+(S.K-1)+10 :=
  ((A.timing s).gap.read k).2.2.2.2.1

theorem bounds_right {i : ℕ} (h : i < A.n true) :
    ((A.schedule s).finish 0 false : ℤ)+2 ≤ A.time s true i ∧
      A.time s true i + 2*A.width true i+2 ≤ (A.schedule s).b := by
  have b := A.bounds true i h
  have := A.prefix_cost true i h
  have := A.outward s
  have := S.ample
  have := A.W.margins
  have := Timing.wide (S := S) 0
  simp only [time,width,ite_true] at *
  omega

theorem bounds_left {i : ℕ} (h : i < A.n false) :
    ((A.schedule s).finish 0 true : ℤ)+2 ≤ A.time s false i ∧
      A.time s false i + 2*A.width false i+2 ≤ (A.schedule s).pr := by
  have b := A.bounds false i h
  have := A.prefix_cost false i h
  have := A.returning s
  have := S.ample
  have := A.W.margins
  have := Timing.wide (S := S) 2
  simp only [time,width,Bool.false_eq_true,ite_false] at *
  omega

theorem ordered (f : Bool) {i j : ℕ} (l : i < j) (u : j < A.n f) :
    A.time s f i + 2*A.width f i < A.time s f j := by
  have g := A.spaced f i j l u
  have := S.ample
  have := S.reserve
  have := A.prefix_cost f i (l.trans u)
  have := A.small f
  have := A.mono f l.le
  cases f <;> simp only [time,ite_true,Bool.false_eq_true,ite_false] at * <;> omega

theorem target_at (f : Bool) {i : ℕ} (h : i < A.n f) : target S.R (A.x f i) := by
  have := A.W.east
  have := A.W.west
  have := A.W.mid
  have := S.ample
  have g := A.bounds f i h
  unfold target
  rw [abs_eq_max_neg]
  split at g <;> omega

theorem spacing (f : Bool) {i j : ℕ} (l : i < A.n f) (u : j < A.n f) (ne : i ≠ j) :
    200*S.E ≤ |A.x f i-A.x f j| := by
  rw [abs_eq_max_neg]
  rcases lt_or_gt_of_ne ne with t|t
  · have g := A.spaced f i j t u
    split at g <;> omega
  have g := A.spaced f j i t l
  split at g <;> omega

end TriAPX.Patch.Anchors
