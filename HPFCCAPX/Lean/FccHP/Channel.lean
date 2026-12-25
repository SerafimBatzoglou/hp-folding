module

public import FccHP.CenterGaps

/-! A physical channel starting at an actual oriented HHH. Following
the phase for any finite number of steps loses only three piece
bounds per step from the radius of the clean neighborhood. -/
@[expose] public section
namespace FccHP.Fold
variable {w : Word} {f : Fold w} {q k M n R T h : ℕ} {L : Alphabet q k M}
  {v : Site} {P : ℕ → f.Post L R T}

structure Channel (f : Fold w) (L : Alphabet q k M) (R T : ℕ)
    (v : Site) (n h : ℕ) (P : ℕ → f.Post L R T) : Prop where
  axis : (P 0).Axis v
  step : ∀ s : ℕ, s < h →
    (P (s+1)).dock.d = (P s).dock.d ∧
    (P (s+1)).tag = (P s).tag.next.next ∧
    f.pos (P (s+1)).i ∈ box (3*M) (f.pos (P s).i) ∧
    f.Transition L R T v n (f.pos (P s).i) (f.pos (P (s+1)).i) (P s).tag

theorem Post.channel (A : f.Post L R T) (scale : Scale R T M) (axis : A.Axis v)
    (ok : f.Local L R T (f.pos A.i) (n+20*M+3*M*h)) (space : n+7*M+6 ≤ R/4) :
    ∃ P, P 0 = A ∧ f.Channel L R T v n h P := by
  induction h generalizing A with
  | zero => exact ⟨fun _ => A,rfl,axis,fun _ e => (Nat.not_lt_zero _ e).elim⟩
  | succ h ih =>
    rw [Nat.mul_succ] at ok
    obtain ⟨B,norm,t,close,cut⟩ := A.next_section scale axis (ok.shrink (by omega)) space
    obtain ⟨P,start,path⟩ := ih B (axis.parallel (.inl norm)) (ok.shift close (by omega))
    let Q : ℕ → f.Post L R T := fun s => Nat.casesOn s A P
    refine ⟨Q,rfl,axis,?_⟩
    intro s hs
    cases s with
    | zero =>
      change (P 0).dock.d = A.dock.d ∧ (P 0).tag = A.tag.next.next ∧
        f.pos (P 0).i ∈ box (3*M) (f.pos A.i) ∧
        f.Transition L R T v n (f.pos A.i) (f.pos (P 0).i) A.tag
      rw [start]
      exact ⟨norm,t,close,cut⟩
    | succ s => exact path.step s (by omega)

namespace Channel
variable (g : f.Channel L R T v n h P)
include g

theorem near (s : ℕ) (le : s ≤ h) :
    f.pos (P s).i ∈ box (3*M*s) (f.pos (P 0).i) := by
  induction s with
  | zero => exact box_refl _ _
  | succ s ih =>
    rw [Nat.mul_succ]
    exact box_add (ih (by omega)) (g.step s le).2.2.1

theorem normal (s : ℕ) (le : s ≤ h) : (P s).dock.d = (P 0).dock.d := by
  induction s with
  | zero => rfl
  | succ s ih => exact (g.step s le).1.trans (ih (by omega))

theorem axes (s : ℕ) (le : s ≤ h) : (P s).Axis v :=
  g.axis.parallel (.inl (g.normal s le))

theorem advance {s : ℕ} (lt : s < h) (free : ¬L.optional (P s).tag)
    {i : ℤ} (pad : -(n : ℤ) < i ∧ i < n) :
    f.Joined L v (f.pos (P s).i) (P s).tag (f.pos (P (s+1)).i) (P (s+1)).tag.flip i i := by
  have step := g.step s lt
  rw [step.2.1]
  exact step.2.2.2.advance free pad

end Channel
end FccHP.Fold
