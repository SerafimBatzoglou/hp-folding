module

public import CubicHP.LayoutCells

/-! Exact total and final wire of a bounded simulation without traversing its gates. -/
@[expose] public section
namespace CubicHP.Wires.Layout

open Sim
variable {M : Computer} (E : Enumeration M) {n : ℕ} {X : Type}
  {p : Rates} {f : Pin M n → Expr X}

def number (p : Rates) (m : ℕ) : Pin M n → ℕ
  | .inl q => m + ordinal E q * p.q - 1
  | .inr (i,s) => m + prior E p n i.val + order s * p.cell n i.val - 1

theorem Prices.locations (h : Prices p f) (m : ℕ) (ρ : X → ℕ) (δ : Pin M n → ℕ) :
    (layer f (E.pins n) m ρ δ).locations = number E p m := by
  funext y
  rcases y with q|⟨i,s⟩
  · exact h.state_slot E _ _ _ _
  · exact h.cell_slot E _ _ _ _ _

def updates (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => updates n t + total E (later E) (n+t)

def windowSize (n t : ℕ) := total E first (n+t) + updates E n t

def lastPin (w : Pin M n) (t m : ℕ) :=
  if t = 0 then number E first m w else
    number E (later E) (m + windowSize E n t - total E (later E) n) w

theorem observe_shape (w : Pin M n) (t m : ℕ) (r : Rates) (m₀ : ℕ) :
    let b := observe E w t m (number E r m₀)
    b.rows.length = updates E n t ∧
    b.out = if t = 0 then number E r m₀ w else
      number E (later E) (m + updates E n t - total E (later E) n) w := by
  induction t generalizing m m₀ r with
  | zero => exact ⟨rfl,rfl⟩
  | succ t ih =>
    have h := prices_later (n := n+t) E
    simp only [observe,before,front,List.length_append,layer_size,h.whole E,
      h.locations E,Nat.succ_ne_zero,ite_false]
    have a := ih (m + total E (later E) (n+t)) (later E) m
    dsimp only at a
    rw [a.1,a.2,updates]
    constructor
    · omega
    split
    next e =>
      subst t
      simp [updates]
    next => rw [show m + total E (later E) (n+t) + updates E n t =
      m + (updates E n t + total E (later E) (n+t)) by omega]

theorem shape {d : ℕ} (start : Fin d) (a : Pattern d) (w : Pin M n)
    (t m : ℕ) (ρ : Fin d → ℕ) :
    let b := device E start a w t m ρ
    b.rows.length = windowSize E n t ∧ b.out = lastPin E w t m := by
  have h := prices_initial (M := M) (n := n+t) start a
  simp only [device,before,front,List.length_append,layer_size,h.whole E,h.locations E]
  have s := observe_shape E w t (m + total E first (n+t)) first m
  dsimp only at s
  simp only [s.1,s.2,lastPin,windowSize,Nat.add_assoc,true_and]

end CubicHP.Wires.Layout
