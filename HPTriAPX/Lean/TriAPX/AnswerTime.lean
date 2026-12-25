module
public import TriAPX.SelectionTime

/-! Give the companion amplifier's reverse machine exactly the
state obtained by restricting the triangular decoder to one copy. -/
@[expose] public section
namespace TriAPX.Transfer
open CubicHP.Machine CubicHP.Machine.Stack CubicHP.Ratios Source.Ternary
open CubicHP.Amplify CubicHP.Normalize Program
variable {T : Task} (A : T.Approximation) (H : Hardware T)

def restored (z : Pins.Input A)
    (y : Assignment (Source.Rows.vars (Pins.amplified A H amplifier z))) :
    Pins.SplitInput A H :=
  ⟨z,Source.Packet.project _ y⟩

theorem restore_eq (z : Pins.Input A)
    (y : Assignment (Source.Rows.vars (Pins.amplified A H amplifier z))) :
    Pins.fromSplit A H (restored A H z y) =
      candidate amplifier (H.family A z.ratio z.src) z.test
        (Source.Rows.read (Pins.amplified A H amplifier z) y) :=
  Pins.agree (fun i => (encodedAt amplifier (H.family A z.ratio z.src) i).out)
    (candidate amplifier (H.family A z.ratio z.src)) z.test (Source.Packet.project _ y)

variable {U : Type} {x : U → Tape}

theorem restoreTime (z : U → Pins.Input A)
    (y : ∀ u, Assignment (Source.Rows.vars (Pins.amplified A H amplifier (z u))))
    (src : Fast (fun u => (z u).ratio) x (fun u => Pins.payload A (z u)))
    (d : Reading (fun u => (z u).ratio) x y) :
    Fast (fun u => (z u).ratio) x
      (fun u => binary (Pins.fromSplit A H (restored A H (z u) (y u)))) := by
  have n := Pins.count_from (Pins.signed A H).vars src
  have t := d.original n
  exact (src.pair t).trans
    ((Pins.fromSplit_fast A H).pull (fun u => restored A H (z u) (y u)))

theorem answerTime (g : U → Factor × T.Input)
    (f : ∀ u, Fold (word A H (g u).1 (g u).2))
    (j : ∀ u, Fin (levels A (g u).1))
    (c : ∀ u, Fin ((gap.pack (tests A H (g u))).k (j u)))
    (src : Fast (fun u => (g u).1) x (fun u => given T.enc (g u)))
    (d : Reading (fun u => (g u).1) x (fun u => gap.result (tests A H (g u)) (f u)))
    (i : Count (fun u => (g u).1) x (fun u => (j u).val))
    (p : Count (fun u => (g u).1) x (fun u => (c u).val)) :
    Fast (fun u => (g u).1) x (fun u => binary (Source.Family.answer
      (positive A (g u).1) (H.family A (g u).1 (g u).2) (f u) (j u) (c u))) := by
  let z := fun u => (⟨(g u).1,(g u).2,j u⟩ : Pins.Input A)
  have r := Reading.copy gap (B := fun u => tests A H (g u))
    (y := fun u => gap.result (tests A H (g u)) (f u)) d ((familyTime A H).pull src) j c i p
  have t := restoreTime A H z (fun u => gap.candidate (tests A H (g u)) (f u) (j u) (c u))
    (src.first.pair (src.second.pair i)) r
  apply t.congr
  intro u
  exact congrArg binary (restore_eq A H (z u)
    (gap.candidate (tests A H (g u)) (f u) (j u) (c u)))

end TriAPX.Transfer
