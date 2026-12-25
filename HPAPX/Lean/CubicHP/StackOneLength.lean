module

public import CubicHP.StackSeries

/-! A complete feasibility and objective branch for any valid candidate prefix. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Pins

open Sim Wires.Layout
variable {U V R : Type} {k : U → R} {x : U → Tape}

open BinarySource Computability
variable {T : Task} (H : Hardware T)
    {a : U → Tape} {d t s w m c : U → ℕ} {b : U → Bool → Bool}

theorem branch_fast (src : Fast k x a) (len : Count k x d)
    (time : Count k x t) (score : Count k x s) (width : Count k x w)
    (cut : Fast k x (fun u => encodeNat (c u))) (endBit : ∀ p, Fast k x (fun u => [b u p]))
    (j : ∀ u, Fin (d u+1)) (idx : Count k x (fun u => (j u).val)) (base : Count k x m) :
    Layout.Emits k x (fun u => Wires.Layout.branch H (a u) (t u) (s u) (w u) (c u)
      (b u) (j u) (m u) Wires.Layout.slot) := by
  let start := fun u => Hardware.start (d u)
  let ρ := fun u => @Wires.Layout.slot (bits (d u))
  let f := fun u i => device H.second (start u) (tape (a u) (j u))
    (.inr (Enumeration.atIndex (w u) i,some true)) (s u)
  have read : Observations k x ρ f w := by
    intro W g z i p r l m'
    apply simulate H.second (r.trans (src.pull g)) (count_from len r)
      (fun v => j (g v)) (count_from idx r) (count_from width r) (count_from score r) m'
      (fun v => Enumeration.atIndex _ (i v).val) _ (some true)
    apply ((count_from width r).add l).congr
    intro v
    simp only [Enumeration.atIndex,min_eq_right (i v).isLt.le]
  have verify := simulate H.first src len j idx (.const _ _ 0) time base
    (fun _ => head 0) (.const _ _ 0) (some true)
  have q := base.add verify.len
  have slot0 : Count k x (fun u => ρ u (start u)) := (bit_count len).pred
  have compare := compare_fast (a := start) slot0 q width (size H.second width score)
    cut read (fun _ _ _ => (shape _ _ _ _ _ _ _).1)
  have dummy := flat_constant (a := start) (ρ := ρ) slot0 (q.add compare.len) false
  have test := compare.gate dummy q
    (Layout.Gates.boolean (op := fun u v _ => b u v) (fun v _ => endBit v))
  exact verify.gate test base (Layout.Gates.const k x (operation (· && ·)))

end CubicHP.Machine.Stack.Pins
