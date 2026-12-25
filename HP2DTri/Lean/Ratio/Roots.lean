module
public import Ratio.Refine
public import Ratio.Asymptotic

/-! The root request has empty prefix. Once all root slots clear the
threshold directly there is no need to open any additional families. -/
@[expose] public section
namespace Ratio.Band
open Lanes Pack

def Tasks.empty : Tasks := ⟨fun _ => 0,fun _ => 0⟩
theorem empty_len (x : ℕ) : Tasks.empty.len x = 0 := by
  change field 0 16 16 = 0
  decide +kernel

def threshold (p : Bool) := if p then 6 else 7

def rootTest (S : Stage) (x : ℕ) :=
  let t := threshold (S.level.pos x)
  decide (115+t ≤ get (S.level.read 0) x) || S.tasks.ref x 0 1 t

def stagePaid (X : Level) :=
  every X.count (meets width (X.read 0) (choose X.tags (fill width 122) (fill width 121)))

theorem paid_direct {X : Level} (v : X.Valid) (h : stagePaid X) {x : ℕ} (b : x < X.count)
    (A : Tasks) : rootTest ⟨X,A,false⟩ x := by
  have w := b.trans_le v.small
  have all := all_bits h _ b
  have h1 : Bounded width (X.read 0) 511 :=
    fun j hj => (v.bounded _ j hj).trans (by decide)
  have h2 : Bounded width (choose X.tags (fill width 122) (fill width 121)) 511 := by
    intro i hi
    rw [get_choose v.uniform _ _ i hi,get_fill (by decide) _ _ hi,get_fill (by decide) _ _ hi]
    split <;> decide
  rw [bit_meets h1 h2 w,get_choose v.uniform _ _ x w,get_fill (by decide) _ _ w,
      get_fill (by decide) _ _ w] at all
  apply Bool.or_eq_true_iff.mpr
  left
  apply decide_eq_true
  change 115 + threshold (X.pos x) ≤ get (X.read 0) x
  rcases solid_bit v.uniform _ w with g|g
  · rw [Level.pos,g,show (!Nat.beq 0 0) = false by decide]
    exact (show 122 ≤ get (X.read 0) x by simpa [g] using all)
  · rw [Level.pos,g,show (!Nat.beq 1023 0) = true by decide]
    exact (show 121 ≤ get (X.read 0) x by simpa [g] using all)

theorem root_ok {S : Stage} {w : Flags} {x : ℕ} (g : S.Good w x)
    (ne : w ≠ []) (test : rootTest S x) : ShortPlan w := by
  let t := threshold (S.level.pos x)
  have goal : Goal w [] t := by
    rcases Bool.or_eq_true_iff.mp test with a|b
    · have h : 115+t ≤ get (S.level.read 0) x := of_decide_eq_true a
      have entry : S.level.value x 0 = some ((get (S.level.read 0) x : ℤ)-115) := by
        rw [Level.value,ite_eq_right (by omega)]
      obtain ⟨s,e,p⟩ := g.1.2.2 0 _ entry
      exact Or.inr ⟨s,e,by omega⟩
    · exact S.tasks.ref_ok g.2.1 b
  rcases goal with ok|⟨s,walk,p⟩
  · exact ok
  · apply one_case (w := w) walk
    apply Paid.compare
    have eq : (t : ℤ) = 7 - left w := by
      unfold t threshold
      rw [g.1.2.1]
      cases w with
      | nil => contradiction
      | cons k w => cases k <;> rfl
    unfold Paid
    unfold Level.Bill at p
    omega

structure Proved (S : Stage) (n : ℕ) : Prop where
  family : ∀ w : Flags, w.length = n → ∃ x, S.Good w x
  paid : ∀ w : Flags, w ≠ [] → w.length ≤ n → ShortPlan w

theorem Base.proved {X : Level} (b : Base X) : Proved ⟨X,Tasks.empty,true⟩ 0 where
  family w e := by
    rw [List.eq_nil_of_length_eq_zero e]
    exact ⟨0,b.real,fun i h => by have := empty_len 0; change i < Tasks.empty.len 0 at h;omega,by simp⟩
  paid w ne h := (ne (List.eq_nil_of_length_eq_zero (by omega))).elim

theorem finish {R : Rules} {n : ℕ} (q : Proved R.child n) (a : R.Valid)
    (c : R.layer.Checked) (paths : R.paths.Ok)
    (root : ∀ x, x < R.layer.parent.count → rootTest R.parent x) :
    Proved R.parent (n+1) := by
  have step : ∀ w : Flags, w.length = n+1 → ∃ x, R.parent.Good w x := by
    rintro (_|⟨k,w⟩) e
    · simp at e
    · obtain ⟨y,m⟩ := q.family w (by simpa using e)
      exact ⟨_,a.advance c paths m k⟩
  refine ⟨step,?_⟩
  intro w ne h
  by_cases e : w.length = n+1
  · obtain ⟨x,g⟩ := step w e
    exact root_ok g ne (root x g.1.1)
  exact q.paid w ne (by omega)

def blankRules (L : Links) (tasks : Tasks) : Rules :=
  ⟨L,tasks,Tasks.empty,⟨fun _ => 0,0⟩,fun _ => 0,fun _ => 0⟩

theorem from_paid {L : Links} {n : ℕ} {tasks : Tasks}
    (previous : Proved ⟨L.child,tasks,L.fresh⟩ n) (c : L.Checked)
    (a : stagePaid L.parent) : Proved ⟨L.parent,Tasks.empty,false⟩ (n+1) := by
  apply finish (R := blankRules L tasks) previous _ c
  · exact fun _ h => (Nat.not_lt_zero _ h).elim
  · exact fun _ b => paid_direct c.new a b _
  · intro y _ k i hi
    change i < Tasks.empty.len _ at hi
    rw [empty_len] at hi
    omega

theorem exact_of_71 {S : Stage} (p : Proved S 71) : TwoThirds :=
  Policy.Sufficient.compile
    (D := profiles.policy Pack.lift geometry certificateA)
    (profiles.selected Pack.lift geometry certificateA) p.paid

end Ratio.Band
