module

public import FccHP.LimitMachine

/-! If a trace respects the cap at every positive step, then the capped machine computes its exact last value. -/
@[expose] public section
namespace FccHP.Limit
open Port (endpoint Fast)
open Program
open Access Series NPComplete.CookLevin
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k : S → ℕ} {N n m t : ℕ}

variable {f : Data → Data}

theorem exact (p : Fast f) (v : Value src i) (b : Value src j)
    (w : S → ℕ → Data) (h : Output src (fun s => w s 0))
    (e : ∀ s k, k < i s → f (w s k) = w s (k+1))
    (z : ∀ s k, k ≤ i s → (w s k).length ≤ j s) :
    Output src (fun s => w s (i s)) := by
  obtain ⟨r,hr,ar⟩ := Program.extend (src := id) src v
  obtain ⟨q,hq,aq⟩ := Program.extend (src := id) src b
  obtain ⟨a,u,c⟩ := h
  let x := fun s => Task.mk (r s) (q s) (a s)
  have m := machine p x hr hq ((input id).apply u)
  refine ⟨_,m,?_⟩
  intro s
  change run f (x (src s)) (r (src s)) = _
  rw [ar]
  suffices ∀ k ≤ i s, run f (x (src s)) k = w s k from this _ le_rfl
  intro k
  induction k with
  | zero => exact fun _ => c s
  | succ k ih =>
    intro t
    rw [run,ih (by omega),e s k t]
    exact List.take_of_length_le ((z s (k+1) t).trans (aq s).ge)

theorem poly (h : Output src a) (p : Polynomial ℕ) :
    Value src (fun s => p.eval (a s).length) := by
  obtain ⟨w⟩ := Series.compile (F := fun x => unaries (p.eval x.2.length))
    (Series.unary (Keep.budget home p) (by decide)) (by decide) (by decide)
  exact h.apply ⟨w.unary⟩

end FccHP.Limit
