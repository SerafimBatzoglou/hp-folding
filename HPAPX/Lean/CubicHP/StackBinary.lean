module

public import CubicHP.StackIncrement
import Mathlib.Tactic.Ring

/-! Exact binary conversion and the running value of a low-bit-first scan. -/
@[expose] public section
namespace CubicHP.Machine.Stack

open NPComplete.CookLevin Computability Polynomial

variable {U R : Type} {k : U → R} {x : U → Tape} {n : U → ℕ}

theorem Fast.inc {y : U → Tape} (a : Fast k x y) :
    Fast k x (fun u => Stack.inc (y u)) := by
  apply a.trans
  apply Fast.linear (carry ;;ₛ send .work .data) 4 5
  intro u f
  simpa only [List.length_nil,Nat.mul_zero,Nat.add_zero,List.reverse_nil,List.nil_append,
    ready] using carry_run (y u) [] f

theorem Count.binary (a : Count k x n) :
    Fast k x (fun u => encodeNat (n u)) := by
  let s := fun (_ : U) (i : ℕ) => encodeNat i
  apply Fast.fold (a := s) a (Fast.const _ _ (encodeNat 0))
  · intro r
    obtain ⟨P,b⟩ := a.bound r
    exact ⟨P,fun u e i hi => (enc_len i).trans (hi.trans (b u e))⟩
  · exact (Advance.state k x n s).inc.congr fun _ => inc_nat _

/-- When the input is the parameter, the finitely many states of its trace
    have a common length bound. -/
theorem individual (x : U → Tape) (n : U → ℕ) (s : U → ℕ → Tape) : RangeBound id x n s := by
  intro r
  let f (i : Fin (n r + 1)) := (s r i.val).length
  refine ⟨C (Finset.univ.sup f),?_⟩
  intro u e i hi
  change u = r at e
  subst u
  rw [eval_C]
  exact Finset.le_sup (f := f) (Finset.mem_univ (⟨i,by omega⟩ : Fin (n r+1)))

structure Scan where
  rest : Tape
  total : ℕ
  weight : ℕ

namespace Scan

def pack (s : Scan) := pairBits s.rest (pairBits (unary s.total) (unary s.weight))
def step (s : Scan) :=
  Scan.mk s.rest.tail
    (if s.rest.head?.getD false then s.total+s.weight else s.total) (s.weight+s.weight)

def read (x : Tape) (i : ℕ) := step^[i] ⟨x,0,1⟩

theorem read_next (w : Tape) (i : ℕ) : read w (i+1) = step (read w i) :=
  Function.iterate_succ_apply' _ _ _

theorem invariant (w : Tape) (i : ℕ) :
    (read w i).rest = w.drop i ∧
      (read w i).total + (read w i).weight * Wires.value (read w i).rest = Wires.value w := by
  induction i with
  | zero => simp [read]
  | succ i ih =>
    rw [read_next]
    constructor
    · simp only [step,ih.1]
      exact (show (w.drop i).tail = (w.drop i).drop 1 by cases w.drop i <;> rfl).trans
        List.drop_drop
    · generalize read w i = q at *
      have e := ih.2
      rw [← e,Wires.decompose q.rest]
      have eq : Wires.digit q.rest 0 = q.rest.head?.getD false := by cases q.rest <;> rfl
      rw [eq]
      cases h : q.rest.head?.getD false <;> simp [step,h] <;> ring

theorem result (w : Tape) : (read w w.length).total = Wires.value w := by
  obtain ⟨e,h⟩ := invariant w w.length
  simpa [e,Wires.value] using h

end Scan

end CubicHP.Machine.Stack
