module

public import CubicHP.StackComparison

/-! A polynomial-time comparison program for arbitrary binary scores. -/
@[expose] public section
namespace CubicHP.Machine.Stack

open NPComplete.CookLevin Polynomial

variable {U R : Type} {k : U → R} {x : U → Tape}

theorem Fast.andBits {a b : U → Bool} (p : Fast k x (fun u => [a u]))
    (q : Fast k x (fun u => [b u])) :
    Fast k x (fun u => [a u && b u]) := by
  apply (p.guard q (Fast.const _ _ [false])).congr
  intro u
  cases a u <;> rfl

theorem Fast.orBits {a b : U → Bool} (p : Fast k x (fun u => [a u]))
    (q : Fast k x (fun u => [b u])) :
    Fast k x (fun u => [a u || b u]) := by
  apply (p.guard (Fast.const _ _ [true]) q).congr
  intro u
  cases a u <;> rfl

theorem Fast.compareBits {a b : U → Tape} (p : Fast k x a) (q : Fast k x b) :
    Fast k x (fun u => [decide (Wires.value (a u) ≤ Wires.value (b u))]) := by
  let n := fun u => (a u).length+(b u).length
  let s := fun u i => [partialCmp (a u) (b u) i]
  have size : RangeBound k x n s := fun _ => ⟨C 1,fun _ _ _ _ => by rw [eval_C]; exact le_rfl⟩
  have step : Advance k x n s := by
    have i := Advance.index k x n s
    have A := ((p.atStep (s := s) n).discard i).inspect (fun o => o.getD false)
    have B := ((q.atStep (s := s) n).discard i).inspect (fun o => o.getD false)
    have C : Fast (tag k n) (fun v => argument x s v.1 v.2.val)
        (fun v => [partialCmp (a v.1) (b v.1) v.2.val]) := Advance.state k x n s
    apply (A.guard (B.andBits C) (B.orBits C)).congr
    intro v
    dsimp only [s,partialCmp,decideBit]
    split <;> rfl
  exact (Fast.fold ((Count.len p).add (Count.len q)) (Fast.const k x [true]) size step).congr
    fun u => congrArg (fun b => [b]) (result_cmp (a u) (b u))

theorem Fast.binaryLE {a b : U → ℕ}
    (p : Fast k x (fun u => Computability.encodeNat (a u)))
    (q : Fast k x (fun u => Computability.encodeNat (b u))) :
    Fast k x (fun u => [decide (a u ≤ b u)]) :=
  (p.compareBits q).congr fun u => by simp only [Wires.value_nat]

end CubicHP.Machine.Stack
