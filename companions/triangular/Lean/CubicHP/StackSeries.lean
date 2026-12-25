module

public import CubicHP.StackDevice
public import CubicHP.LayoutSeries

/-! Generate comparisons including the shortcut that drops all digit simulations. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Pins

open Sim Wires.Layout
variable {U V R : Type} {k : U → R} {x : U → Tape}

open Computability Wires
variable {X : U → Type} {ρ : ∀ u, X u → ℕ} {a : ∀ u, X u} {f : ∀ u, ℕ → Gen (X u)}
    {c q w m : U → ℕ}

def Observations (k : U → R) (x : U → Tape) {X : U → Type}
    (ρ : ∀ u, X u → ℕ) (f : ∀ u, ℕ → Gen (X u)) (w : U → ℕ) :=
  ∀ (W : Type) (g : W → U) (z : W → Tape) (i : ∀ v, Fin (w (g v))) (b : W → ℕ),
    Fast (fun v => k (g v)) z (fun v => x (g v)) →
    Count (fun v => k (g v)) z (fun v => (i v).val) →
    Count (fun v => k (g v)) z b →
    Layout.Emits (fun v => k (g v)) z
      (fun v => f (g v) (i v).val (b v) (ρ (g v)))

theorem flat_constant (addr : Count k x (fun u => ρ u (a u))) (base : Count k x m) (b : Bool) :
    Layout.Emits k x (fun u => constant (a u) b (m u) (ρ u)) :=
  Built.lit (j := a) addr (flag (b = true)) _ base

theorem retained (addr : Count k x (fun u => ρ u (a u)))
    (base : Count k x m) (width : Count k x w) (price : Count k x q)
    (cut : Fast k x (fun u => encodeNat (c u))) (sim : Observations k x ρ f w)
    (cost : ∀ u i j, (f u i j (ρ u)).rows.length = q u) :
    Layout.Emits k x (fun u => chain (f u) (c u) (constant (a u) true) (w u) (m u) (ρ u)) := by
  have stop := base.add (width.mul price)
  apply Layout.Emits.make
  · exact (stop.add width).congr fun u => (sequence_out _ _ _ _ _ _ _ (cost u)).symm
  · have obs (W : Type) (g : W → U) (z : W → Tape) (i : ∀ v, Fin (w (g v)))
        (r : Fast (fun v => k (g v)) z (fun v => x (g v)))
        (j : Count (fun v => k (g v)) z (fun v => (i v).val)) :
        Layout.Emits (fun v => k (g v)) z
          (fun v => digitBlock (f (g v)) (w (g v)) (q (g v)) (m (g v)) (ρ (g v)) (i v).val) :=
      sim _ g z i _ r j ((count_from base r).add
        (((count_from width r).sub j.succ).mul (count_from price r)))
    change Rows k x _
    simp only [fun u => series (a u) (f u) (c u) (w u) (q u) (m u) (ρ u) (cost u)]
    refine Rows.append (Rows.append (Rows.back width ?_)
      (Rows.of_emit (flat_constant (ρ := ρ) (a := a) addr stop true))) (Rows.all width ?_)
    · intro W g z i r j
      exact Rows.of_emit (obs _ g z i r j)
    · intro W g z i r j
      apply Rows.gate
      · exact (obs _ g z i r j).out
      · exact (count_from stop r).add j
      · apply Layout.Gates.boolean
        exact Scale.advance_gate (r.trans (cut.pull g)) j

theorem compare_fast (addr : Count k x (fun u => ρ u (a u)))
    (base : Count k x m) (width : Count k x w) (price : Count k x q)
    (cut : Fast k x (fun u => encodeNat (c u))) (sim : Observations k x ρ f w)
    (cost : ∀ u i j, (f u i j (ρ u)).rows.length = q u) :
    Layout.Emits k x (fun u => Wires.Layout.compare (a u) (w u) (c u) (f u) (m u) (ρ u)) := by
  have yes := retained (a := a) addr base width price cut sim cost
  have no := flat_constant (a := a) (ρ := ρ) addr base true
  apply Fast.congr (gate_if (Scale.shift_zero cut width) yes no)
  intro u
  by_cases e : c u / 2^w u = 0 <;> simp only [Wires.Layout.compare,e,↓reduceIte]

end CubicHP.Machine.Stack.Pins
