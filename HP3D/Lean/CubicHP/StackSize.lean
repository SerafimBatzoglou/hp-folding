module

public import CubicHP.StackMachine

/-! A saved frame is arbitrary, and no stack can grow faster than the instruction count. -/
@[expose] public section
namespace CubicHP.Machine.Stack

theorem pop_size (s : Store) (k j : Port) : ((pop s k) j).length ≤ (s j).length := by
  by_cases h : j = k
  · subst j; simp [pop,set]
  · simp [pop,set,h]

theorem push_size (s : Store) (k j : Port) (b : Bool) :
    ((push s k b) j).length ≤ (s j).length + 1 := by
  by_cases h : j = k
  · subst j; simp [push,set]
  · simp [push,set,h]

theorem Run.size {p : Code} {s v : Store} {n : ℕ} (h : Run p s v n) (j : Port) :
    (v j).length ≤ (s j).length + n := by
  induction h with
  | skip => omega
  | put => exact push_size _ _ _ _
  | seq _ _ a b => omega
  | @exit k _ _ s _ _ _ _ _ _ ih =>
    have := pop_size s k j
    omega
  | @«repeat» k _ _ s _ _ _ _ _ _ _ _ _ ih ir =>
    have := pop_size s k j
    omega

def ready (x f : Tape) := pack x [] f []

/-- Uniform over an arbitrary saved frame. Only the data stack changes. -/
def Acts (p : Code) (x y : Tape) (n : ℕ) : Prop :=
  ∀ f, ∃ t, t ≤ n ∧ Run p (ready x f) (ready y f) t

namespace Acts
variable {p q : Code} {x y z : Tape} {i j : ℕ}

theorem size (h : Acts p x y i) : y.length ≤ x.length + i := by
  obtain ⟨_,a,b⟩ := h []
  exact (b.size .data).trans (Nat.add_le_add_left a _)

theorem weaken (h : Acts p x y i) (le : i ≤ j) : Acts p x y j := by
  intro f
  obtain ⟨t,a,b⟩ := h f
  exact ⟨t,a.trans le,b⟩

theorem seq (a : Acts p x y i) (b : Acts q y z j) :
    Acts (p ;;ₛ q) x z (i+j+1) := by
  intro f
  obtain ⟨t,ht,h⟩ := a f
  obtain ⟨u,hu,g⟩ := b f
  exact ⟨t+u+1,by omega,h.seq g⟩

theorem skip (x : Tape) : Acts .skip x x 1 := fun _ => ⟨1,le_rfl,.skip _⟩

end Acts

end CubicHP.Machine.Stack
