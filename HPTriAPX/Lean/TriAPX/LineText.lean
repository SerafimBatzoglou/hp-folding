module
public import TriAPX.LineBuild

/-! One list of triples supplies either visit, with a common physical
placement. The opposite reading reverses every strip traversal as well
as the order of the list. -/
@[expose] public section
namespace TriAPX.Strip.Line
variable (A : Line) (b rev : Bool) (k : ℕ)

theorem tick_pos (i : ℕ) : 0 < A.tick i :=
  add_pos_of_nonneg_of_pos (A.nonneg i).2 (A.space i)

theorem earlier {i j : ℕ} (h : i < j) :
    A.tick i + steps (A.label i) < A.tick j :=
  (A.fits j h le_rfl).trans_lt (lt_add_of_pos_right _ (A.space j))

def text : Triples (Fin k) where
  s := (A.time k).toNat
  pos i := (A.tick i).toNat + 1
  tag i := A.label i
  positive i := A.positive i
  stop i := by
    have g := A.fits k i.isLt le_rfl
    have := A.tick_pos i
    unfold steps at g
    omega
  apart i j ne := by
    have := A.tick_pos i
    have := A.tick_pos j
    rcases lt_or_gt_of_ne ne with l|l
    · have g := A.earlier (show i.val < j.val from l)
      unfold steps at g
      omega
    have g := A.earlier (show j.val < i.val from l)
    unfold steps at g
    omega

theorem size : ((A.text k).s : ℤ) = A.time k := Int.toNat_of_nonneg (A.nonneg k).2

theorem clock_at (i : Fin k) :
    ((A.text k).pos i : ℤ)-1 = A.tick i := by
  have := A.tick_pos i
  simp only [text]
  omega

theorem text_order {i j : Fin k} (h : i < j) : (A.text k).pos i < (A.text k).pos j := by
  have a := A.clock_at k i
  have c := A.clock_at k j
  have g := A.earlier (show i.val < j.val from h)
  unfold steps at g
  omega

def row := (A.build b k).path.facing rev

theorem row_length : (A.row b rev k).len = A.time k := by
  cases rev <;> exact (A.build b k).length

theorem row_sites {z : Site} (h : (A.row b rev k).visits z) :
    0 ≤ z.1 ∧ z.1 ≤ A.x k ∧ band b z.2 ∧
    (z.1 = 0 → z.2 = height b) ∧ (b = false → z.1 = A.x k → z.2 = 0) := by
  apply (A.build b k).sites
  cases rev
  · exact h
  exact (Route.reverse_visits _ _).mp h

theorem trace (i : Fin k) (t : ℤ) (l : 0 ≤ t) (u : t ≤ steps (A.label i)) :
    (A.row b rev k).atTime ((((A.text k).facing rev).pos i : ℤ)-1+t) =
      walk (A.label i) b (if rev then !b else b) t + A.shift i := by
  cases rev
  · change (A.build b k).path.atTime (((A.text k).pos i : ℤ)-1+t) = _
    rw [A.clock_at]
    exact (A.build b k).trace _ i.isLt t l u
  have q := A.clock_at k i
  have s := A.size k
  have v := (A.text k).stop i
  change (A.text k).pos i+4*A.label i+6 ≤ (A.text k).s at v
  have e : (A.build b k).path.len - (((A.text k).mirror.pos i : ℤ)-1+t) =
      A.tick i+(steps (A.label i)-t) := by
    rw [(A.build b k).length]
    change A.time k - ((((A.text k).s-((A.text k).pos i+4*A.label i+6) : ℕ) : ℤ)-1+t) = _
    unfold steps
    omega
  change (A.build b k).path.atTime ((A.build b k).path.len -
    (((A.text k).mirror.pos i : ℤ)-1+t)) = _
  rw [e,(A.build b k).trace _ i.isLt _ (by omega) (by omega),Strip.flip_clock]
  rfl

end TriAPX.Strip.Line
