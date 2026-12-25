module

public import SquareHP.Column

/-! A straight column spanning the arms forces every contact in the fold
    to join consecutive rows, on the page set by that column. -/
@[expose] public section
namespace SquareHP.Rails.Size.Program
variable {s : Size} (B : s.Program) (f : Fold B.schedule.tape.word)
  {i j k l : HPos B.schedule.tape.word}

theorem line_range (i : HPos B.schedule.tape.word) : B.lineNo i ≤ 20 :=
  Nat.le_of_lt_succ (row_range (B.arm i).isLt).1

theorem line_eq : B.lineNo i = B.lineNo j ↔ B.arm i = B.arm j :=
  ⟨fun h => Fin.ext (row_inj (B.arm i).isLt (B.arm j).isLt h),
   fun h => by rw [lineNo,lineNo,h]⟩

theorem same_contacts (a : f.graph.Adj i j) (b : f.graph.Adj k l)
    (x : B.lineNo i = B.lineNo k) (y : B.lineNo j = B.lineNo l) :
    f.page i.val j.val = f.page k.val l.val := by
  have h := B.arms.contact f k.property (show l.val ∈ f.mates k.val from b)
  have e := B.line_eq.mp x
  have e' := B.line_eq.mp y
  unfold arm at e e'
  rw [← e,← e'] at h
  exact B.arms.common_page f B.tailed (B.across f i j a)
    (B.arms.contact f i.property a) h

theorem same_order (a : f.graph.Adj i j) (b : f.graph.Adj k l)
    (x : B.lineNo i = B.lineNo k) (y : B.lineNo j = B.lineNo l)
    (ik : i ≠ k) (jl : j ≠ l) :
    B.coord i < B.coord k ↔ B.coord j < B.coord l :=
  B.page_compare f a b (B.same_contacts f a b x y) (by rw [B.line_eq.mp x]) ik jl

namespace Spine
variable {B f} {c : f.graph.ConnectedComponent} (C : B.Spine f c)
  (ok : C.Straight)

include ok

theorem potential_far {r t : ℕ} (lo : r < t) (hi : t ≤ 20) :
    B.arms.potential f (B.arm (C.site r)) (B.arm (C.site (r+1))) =
    B.arms.potential f (B.arm (C.site r)) (B.arm (C.site t)) := by
  induction t, lo using Nat.le_induction with
  | base => rfl
  | succ t ht ih =>
    have off (u : ℕ) (a : r < u) (b : u ≤ 20) : B.arm (C.site u) ≠ B.arm (C.site r) := by
      intro eq
      have e := B.line_eq.mpr eq
      rw [C.site_row ok u b,C.site_row ok r (by omega)] at e
      omega
    exact (ih (by omega)).trans (B.arms.potential_off f B.tailed
      (C.site_step t hi) (off t ht (by omega)) (off (t+1) (by omega) hi))

theorem adjacent_up (a : f.graph.Adj i j) (lt : B.lineNo i < B.lineNo j) :
    B.lineNo i + 1 = B.lineNo j := by
  let t := B.lineNo i
  let u := B.lineNo j
  have upper : u ≤ 20 := B.line_range j
  change t < u at lt
  change t+1 = u
  by_contra ne
  have lo : t+1 < u := by omega
  have sep := B.arms.separates_turn f B.tailed (B.across f)
    (C.site_step t (by omega)) (C.site_step (t+1) (by omega)) (C.site_switch ok t (by omega))
  have diff (z : HPos B.schedule.tape.word) (h : B.lineNo z ≠ t+1) :
      B.arm z ≠ B.arm (C.site (t+1)) :=
    fun e => h ((B.line_eq.mpr e).trans (C.site_row ok _ (by omega)))
  have hi : B.lineNo i ≠ t+1 := Nat.ne_of_lt (Nat.lt_succ_self t)
  have hj : B.lineNo j ≠ t+1 := Ne.symm ne
  have e := B.arms.potential_off f B.tailed a (diff i hi) (diff j hj)
  have x : B.arm (C.site t) = B.arm i := B.line_eq.mp (C.site_row ok t (by omega))
  have y : B.arm (C.site u) = B.arm j := B.line_eq.mp (C.site_row ok u upper)
  have far := C.potential_far ok lo upper
  rw [y] at far
  unfold arm at x
  rw [x] at sep
  exact sep (e.trans far.symm)

theorem adjacent (a : f.graph.Adj i j) :
    B.lineNo i + 1 = B.lineNo j ∨ B.lineNo j + 1 = B.lineNo i := by
  rcases lt_or_gt_of_ne (mt B.line_eq.mp (B.across f i j a)) with h|h
  · exact Or.inl (C.adjacent_up ok a h)
  · exact Or.inr (C.adjacent_up ok a.symm h)

theorem prescribed (a : f.graph.Adj i j) (lt : B.lineNo i < B.lineNo j) :
    f.page i.val j.val =
    f.page (C.site (B.lineNo i)).val (C.site (B.lineNo i+1)).val := by
  have h := C.adjacent_up ok a lt
  have u := B.line_range j
  exact B.same_contacts f a (C.site_step _ (by omega)) (C.site_row ok _ (B.line_range i)).symm
    (h.symm.trans (C.site_row ok _ (by omega)).symm)

end Spine

theorem all_adjacent (low : 672*(s.ceiling-f.score) < s.mobile) (a : f.graph.Adj i j) :
    B.lineNo i + 1 = B.lineNo j ∨ B.lineNo j + 1 = B.lineNo i := by
  obtain ⟨q,h⟩ := B.some_good f low
  exact (B.pick f q).adjacent ((B.good_iff f q).mp h) a

end SquareHP.Rails.Size.Program
