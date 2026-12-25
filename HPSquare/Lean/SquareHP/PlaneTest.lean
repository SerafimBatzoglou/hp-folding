module

public import SquareHP.SquareMaps
public import CubicHP.StackHPVerifier

/-! Test the literal reconstructed third coordinates as well as
    every condition checked by the general step parser. -/
@[expose] public section
namespace SquareHP.Binary.Machines
open CubicHP.Machine CubicHP.Machine.Stack CubicHP.BinarySource

def planar (s : CubicHP.Word) (y : Candidate) := ∀ i, (Walks.point s y i).2.2 = 0

instance (s : CubicHP.Word) (y : Candidate) : Decidable (planar s y) := by
  unfold planar
  infer_instance

theorem validate_eq (s : Word) (y : Candidate) :
    (decode s y).isSome = ((CubicHP.Direction.decode (liftWord s) y).isSome &&
      decide (planar (liftWord s) y)) := by
  cases e : CubicHP.Direction.decode (liftWord s) y with
  | none => simp [decode,e]
  | some f =>
    have eq : Flat f ↔ planar (liftWord s) y := by
      unfold Flat planar
      rw [(Walks.accepted e).2]
    by_cases h : Flat f
    · simp [decode,e,h,eq.mp h]
    simp [decode,e,h,mt eq.mpr h]

variable {U R : Type} {k : U → R} {x : U → Tape}
  {s : U → CubicHP.Word} {y : U → Candidate}

theorem height (a : Fast k x (fun u => binary (y u)))
    (b : Count k x (fun u => (s u).length)) :
    Fast k x (fun u => [decide (planar (s u) (y u))]) := by
  apply Fast.allFin b (fun u i => (Walks.point (s u) (y u) i).2.2 = 0)
  intro W g z i src idx
  have c := src.trans (a.pull g)
  exact (Walks.point_at (w := fun v => s (g v)) (j := i) c idx).third.eq (.const _ _ 0)

theorem validate {w : U → Word} (a : Fast k x (fun u => binary (y u)))
    (b : Count k x (fun u => (liftWord (w u)).length)) :
    Fast k x (fun u => [(decode (w u) (y u)).isSome]) := by
  let s := fun u => liftWord (w u)
  apply ((Walks.validate (w := s) a b).andBits (height (s := s) a b)).congr
  intro u
  rw [validate_eq]

end SquareHP.Binary.Machines
