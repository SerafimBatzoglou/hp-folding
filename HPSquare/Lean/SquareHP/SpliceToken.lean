module

public import SquareHP.TokenClock

/-! Reattach the movement in front of a token. A retained label keeps
    its entire H table. For a changed label the interior is read afresh
    with the times of the original one-word generator. -/
@[expose] public section
namespace SquareHP.Rails.Instance
open Draw
variable (A : Instance) {i k r : ℕ} {x : Site} {S : Site → Prop}

def tokenTable (i k : ℕ) := point ((A.render i k).timer 10)
def tokenSpace (i k : ℕ) := (A.render i k).used 10 (A.first i) (A.last i)

theorem rendered (i : ℕ) (l : k ∈ A.stock.T) :
    Ribbon ((A.render i k).timer 10) (A.tokenTable i k) (A.first i) (A.last i)
      (A.tokenSpace i k) := A.render_ribbon i l

theorem token_run (i : ℕ) (l : k ∈ A.stock.T) (hr : r ≤ 4) :
    Run (A.tokenTable i k r (A.first i)) (A.tokenTable i k r (A.last i))
      (A.elapsed i k r+1) (A.tokenSpace i k r) := by
  have le : A.first i ≤ A.last i := by rw [A.first_eq,A.last_eq]; omega
  exact ((A.rendered i l).lane r hr).run le ((A.render i k).token_tick hr _)

theorem splice_lane (h : i ∈ A.stock.T) (l : k ∈ A.stock.T) (hr : r ≤ 4)
    (move : Run x (A.tokenTable i k r (A.first i)) (A.charge i k r+1) S)
    (meet : ∀ p, S p → A.tokenSpace i k r p → p = A.tokenTable i k r (A.first i)) :
    ∃ v, Reads (A.plan.timer 10 r) v (A.lead i) (A.last i) (fun p => S p ∨ A.tokenSpace i k r p) ∧
      v (A.lead i) = x ∧ v (A.last i) = A.tokenTable i k r (A.last i) ∧
      (i = k → ∀ a, A.first i ≤ a → a ≤ A.last i → v a = A.tokenTable i k r a) := by
  by_cases eq : i = k
  · subst k
    let v (a) := if a = A.lead i then x else A.tokenTable i i r a
    have ab := A.first_eq i
    have bd : A.first i ≤ A.last i := by rw [ab,A.last_eq]; omega
    have keep (a) (lo : A.first i ≤ a) : v a = A.tokenTable i i r a :=
      ite_eq_right (by omega)
    have entry : v (A.lead i) = x := ite_eq_left rfl
    have m : Reads (A.plan.timer 10 r) v (A.lead i) (A.first i) S := by
      rw [ab]
      apply Reads.single (n := A.charge i i r)
      · rw [← ab,entry,keep _ le_rfl]
        exact move
      rw [← ab,A.same_time h r]
    have body := (A.rendered i h).lane r hr
    rw [A.render_self] at body
    obtain ⟨f,p,g,t,u⟩ := body
    have rest : Reads (A.plan.timer 10 r) v (A.first i) (A.last i) (A.tokenSpace i i r) :=
      ⟨f,fun a lo hi => (p _ lo hi).trans (keep _ lo).symm,g,t,u⟩
    exact ⟨v,m.join rest (by omega) bd (A.plan.timer_mono 10 r).monotone
      (fun p a b => (meet p a b).trans (keep _ le_rfl).symm)
      (fun _ => Or.inl) (fun _ => Or.inr),entry,keep _ bd,fun _ a lo _ => keep a lo⟩
  have walk := move.glue (A.token_run i l hr) meet
    (U := fun p => S p ∨ A.tokenSpace i k r p) (fun _ => Or.inl) (fun _ => Or.inr)
  obtain ⟨v,read,a,b⟩ := walk.reletter (A.combined_time h l hr)
  exact ⟨v,read,a,b,fun e => (eq e).elim⟩

end SquareHP.Rails.Instance
