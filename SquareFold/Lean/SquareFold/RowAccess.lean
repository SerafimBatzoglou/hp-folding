module

public import SquareFold.RowMachine

/-! Polynomial-time query of any cell at a specified input index.
K is fixed before the machine is constructed. -/
@[expose] public section
namespace SquareFold.Sweep.Time
open SquareHP CubicHP.Machine CubicHP.Machine.Stack

variable {U R : Type} {k : U → R} {x : U → Tape}
  {n i z : U → ℕ} {w : U → Word}

structure Instruction (k : U → R) (x : U → Tape) (t : U → Ink) : Prop where
  below : Fast k x (fun u => [(t u).below])
  here : Fast k x (fun u => [(t u).here])
  right : Fast k x (fun u => [(t u).right])
  offset : Count k x (fun u => (t u).offset)

structure Access (k : U → R) (x : U → Tape) (a : U → Cell) : Prop where
  below : Check k x (fun u => (a u).below)
  here : Check k x (fun u => (a u).here)
  col : Count k x (fun u => (a u).x)

theorem base (a : Count k x n) : Count k x (fun u => Code.base (n u)) :=
  a.succ.mul ((Count.const _ _ 8).mul (((Count.const _ _ 3).mul a).succ))

theorem width (a : Count k x (fun u => (w u).length)) (K : ℕ) :
    Count k x (fun u => Code.size (w u) K) := (base a).pow _

theorem extent (a : Count k x (fun u => (w u).length)) :
    Count k x (fun u => side (w u)) := ((Count.const _ _ 2).mul a).succ

theorem decoder (a : Count k x z) : Instruction k x (fun u => Code.decode (z u)) := by
  let two := Count.const k x 2
  let one := Count.const k x 1
  exact ⟨(a.modulo two (fun _ => by decide)).eq one,
    ((a.div two (fun _ => by decide)).modulo two (fun _ => by decide)).eq one,
    ((a.div (Count.const k x 4) (fun _ => by decide)).modulo two (fun _ => by decide)).eq one,
    a.div (Count.const k x 8) (fun _ => by decide)⟩

theorem pickBit {p : U → Prop} [DecidablePred p] {b c : U → Bool}
    (h : Check k x p) (l : Fast k x (fun u => [b u])) (r : Fast k x (fun u => [c u])) :
    Fast k x (fun u => [if p u then b u else c u]) := by
  apply (h.out.guard l r).congr
  intro u
  by_cases t : p u <;> simp [t]

theorem Instruction.choose {p : U → Prop} [DecidablePred p] {a b : U → Ink}
    (h : Check k x p) (l : Instruction k x a) (r : Instruction k x b) :
    Instruction k x (fun u => if p u then a u else b u) := by
  refine ⟨(pickBit h l.below r.below).congr ?_,(pickBit h l.here r.here).congr ?_,
    (pickBit h l.right r.right).congr ?_,(h.choose l.offset r.offset).congr ?_⟩
  all_goals intro u; split <;> rfl

theorem program (a : Count k x n) (b : Count k x i) (d : Count k x z) (l : ℕ) :
    Instruction k x (fun u => Code.run (n u) l (z u) (i u)) := by
  induction l generalizing z with
  | zero =>
    exact ⟨Fast.const k x [false],Fast.const k x [false],Fast.const k x [false],Count.const k x 0⟩
  | succ l ih =>
    have e := d.modulo (base a) (fun _ => Code.pos _)
    have q := e.modulo a.succ (fun _ => Nat.succ_pos _)
    exact Instruction.choose (Check.le q b) (decoder (e.div a.succ (fun _ => Nat.succ_pos _)))
      (ih (d.div (base a) (fun _ => Code.pos _)))

theorem access (a : Count k x (fun u => (w u).length)) (b : Count k x i) (d : Count k x z)
    (K : ℕ) : Access k x (fun u =>
      (Code.run (w u).length (2*K+1) (z u) (i u)).atIndex (w u).length (i u)) := by
  have t := program a b d (2*K+1)
  exact ⟨Check.bit t.below,Check.bit t.here,Count.choose t.here
    (Count.choose t.right ((t.offset.add b).sub a) (t.offset.sub b)) (Count.const _ _ 0)⟩

end SquareFold.Sweep.Time
