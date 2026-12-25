module

public import FccHP.LayoutMain

/-! Wire numbers remain invariant under all appended gates and arbitrary later rows. -/
@[expose] public section
namespace FccHP.Layout
open Source Verifier Protect NPComplete.CookLevin
open Format (Data)
variable {D : Source.Device} {d r k n m t : ℕ} {X Y : Type}

def rank (x : Wire t n) := (finSumFinEquiv x).val

theorem same_rank (x : Wire t n) : rank (Valuation.keep x) = rank x := by
  cases x <;> rfl

theorem emit_keeps (b : Bank t) (v : X → b.Pin) (f : Form X) (x : b.Pin) :
    rank ((f.emit b v).keep x) = rank x := by
  induction f generalizing b with
  | leaf _ => rfl
  | lit _ => exact same_rank x
  | bin op l r ih il =>
    let g := l.emit b v
    change rank (Valuation.keep ((r.emit g.next (g.keep ∘ v)).keep (g.keep x))) = _
    rw [same_rank,il]
    exact ih _ _ _

theorem grow_keeps (b : Bank t) (v : X → b.Pin) (n : ℕ) (f : Fin n → Form X) (x : b.Pin) :
    rank ((Bus.grow b v n f).keep x) = rank x := by
  induction n generalizing b with
  | zero => rfl
  | succ k ih =>
    let g := Form.emit b v (f 0)
    change rank ((Bus.grow g.next (g.keep ∘ v) k (fun i => f i.succ)).keep (g.keep x)) = _
    rw [ih]
    exact emit_keeps _ _ _ _

theorem last_gate (b : Bank t) (v : X → b.Pin) (f : Form X) (h : 0 < f.cost) :
    rank (f.emit b v).pin + 1 = t + (f.emit b v).next.n := by
  cases f with
  | leaf => exact False.elim (Nat.lt_irrefl 0 h)
  | lit => rfl
  | bin => rfl

end FccHP.Layout
