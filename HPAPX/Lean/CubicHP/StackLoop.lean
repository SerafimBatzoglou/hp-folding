module

public import CubicHP.StackBranch

/-! Iterate until a returned Boolean signals completion. -/
@[expose] public section
namespace CubicHP.Machine.Stack

open NPComplete.CookLevin Polynomial

def loop (p : Code) :=
  Code.read .data (fun o => o.getD false) fun o => if o.getD false then p else .skip

def again (p : Code) := Code.put .data true ;;ₛ loop p

theorem loop_end (p : Code) (x f : Tape) :
    Run (loop p) (ready (false::x) f) (ready x f) 2 := by
  refine Run.exit (some false) rfl rfl ?_
  unfold ready
  rw [pop_data]
  exact .skip _

theorem loop_body {p : Code} {x y z : Tape} {i j : ℕ}
    (h : Acts p x y i) (g : Acts (loop p) y z j) :
    Acts (loop p) (true::x) z (i+j+1) := by
  intro f
  obtain ⟨t,ht,a⟩ := h f
  obtain ⟨s,hs,b⟩ := g f
  refine ⟨t+s+1,by omega,Run.repeat (some true) rfl rfl ?_ b⟩
  unfold ready
  rw [pop_data]
  exact a

def tick (s : ℕ → Tape) (n i : ℕ) := decide (i < n) :: s (i+1)

theorem loop_run (p : Code) (s : ℕ → Tape) (n m : ℕ)
    (h : ∀ i, i ≤ n → Acts p (s i) (tick s n i) m) :
    Acts (loop p) (true::s 0) (s (n+1)) ((n+1)*(m+1)+2) := by
  induction n generalizing s with
  | zero =>
    have a := h 0 le_rfl
    simp only [tick, Nat.lt_irrefl,decide_false] at a
    simpa only [Nat.zero_add,Nat.one_mul, Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
      using loop_body a (show Acts (loop p) (false::s 1) (s 1) 2 from
        fun f => ⟨2,le_rfl,loop_end _ _ f⟩)
  | succ n ih =>
    have b := ih (fun i => s (i+1)) fun i hi => by
      simpa [tick] using h (i+1) (Nat.succ_le_succ hi)
    have a := h 0 (Nat.zero_le _)
    simp [tick] at a
    rw [Nat.succ_mul (n+1),show (n+1)*(m+1)+(m+1)+2 = m+((n+1)*(m+1)+2)+1 by omega]
    exact loop_body a b

end CubicHP.Machine.Stack
