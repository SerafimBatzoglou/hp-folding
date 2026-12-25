module

public import FccHP.PathCostStep

/-! Separate the single-stage finite-field calculation from address division and remainder. The rule obligation charges the full output symbol. -/
@[expose] public section
namespace FccHP.PathCost
open Port (endpoint Fast)
open Program NPComplete.CookLevin Coding
open Format (Input)
open Column (reindex Read Family)
open Scan (cell flag)
open Iterate (Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k m n : S → ℕ} {N M K A B D : ℕ} {v l : S → ℕ} {T W : ℕ} {R : ℚ}
variable {r : ℕ}

def Stage (big : Large r) :=
  ∀ {X : Type} {z : X → Data} {n k : X → ℕ}, Value z n → Value z k →
    (∀ x, k x < height big (n x)) →
    ∀ a : ∀ x, Symbol r (k x+1), Output z (fun x => List.ofFn (a x)) →
    ∀ j : ∀ x, Coding.Port r (k x), Value z (fun x => (j x).val) →
      Output z (fun x => List.ofFn (Tape.rule big (k x) (a x,j x)))

variable {big : Large r}

theorem child (h : Stage big) (p : Value src n) (q : Value src k)
    (e : ∀ s, k s < height big (n s))
    (a : ∀ s, Symbol r (k s+1)) (z : ∀ s, Address r (k s+1))
    (w : Output src (fun s => (Node.mk (k s+1) (a s) (z s)).data)) :
    Output src (fun s => (Node.down (Tape.rule big) ⟨k s+1,a s,z s⟩).data) := by
  obtain ⟨i,u⟩ := GateTape.pass (i := fun s => (z s).val) (b := fun s => List.ofFn (a s)) w
  have y := HeightCost.packetsCost big p q (fun s => (e s).le)
  exact (i.mod y).word.append (h p q e a u (fun s => (split (z s)).1) (i.div y))

theorem successor (w : Node r) (e : w.level = K+1) :
    ∃ a z, w = ⟨K+1,a,z⟩ := by
  rcases w with ⟨i,a,z⟩
  change i = K+1 at e
  subst i
  exact ⟨_,_,rfl⟩

theorem descend (h : Stage big) (p : Value src n) (q : Value src k)
    (e : ∀ s, k s < height big (n s)) (x : S → Node r)
    (v : ∀ s, (x s).level = k s+1) (w : Output src (fun s => (x s).data)) :
    Output src (fun s => (Node.down (Tape.rule big) (x s)).data) := by
  choose a z u using fun s => successor (x s) (v s)
  rw [funext u] at w ⊢
  exact child h p q e a z w

end FccHP.PathCost
