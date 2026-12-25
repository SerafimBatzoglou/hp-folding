module

public import CubicHP.Tabulate

/-! Unary quotients and remainders, tape indexing and slices. -/
@[expose] public section
namespace CubicHP.Ratio.Cost
open CubicHP.Machine.Stack

variable {U : Type} {x y : U → Bits} {m n : U → ℕ}

def trial (m n i : ℕ) := if 0 < n ∧ i * n ≤ m then i else 0

theorem quotient (m n : ℕ) :
    trial m n (Search.winner (trial m n) (m+1)) = m / n := by
  by_cases h : 0 < n
  · have e : trial m n (m / n) = m / n := by
      simp [trial,h,Nat.div_mul_le_self]
    have le := Search.wins (trial m n) (Nat.lt_succ_of_le (Nat.div_le_self m n))
    rw [e] at le
    refine le_antisymm ?_ le
    generalize Search.winner _ _ = i
    unfold trial
    split
    · exact (Nat.le_div_iff_mul_le h).mpr (by tauto)
    exact Nat.zero_le _
  simp [trial,show n = 0 by omega]

theorem Num.div (a : Num x m) (b : Num x n) : Num x (fun u => m u / n u) := by
  have step {V : Type} (g : V → U) {w : V → Bits} {j : V → ℕ}
      (s : Writes w (fun v => x (g v))) (i : Num w j) :
      Num w (fun v => trial (m (g v)) (n (g v)) (j v)) := by
    have d := b.via g s
    exact (((Num.lit _ 0).lt d).and (Num.cmp (i.mul d) (a.via g s))).cond i (Num.lit _ 0)
  have ix := Num.winner a.succ (f := fun u => trial (m u) (n u)) step
  exact (step id (Writes.input x) ix).congr fun u => quotient (m u) (n u)

theorem Num.mod (a : Num x m) (b : Num x n) : Num x (fun u => m u % n u) :=
  (a.sub (b.mul (a.div b))).congr fun _ => Nat.mod_eq_sub_mul_div.symm

theorem Writes.len (a : Writes x y) : Num x (fun u => (y u).length) := Count.len a

theorem Writes.drop (a : Writes x y) (b : Num x n) :
    Writes x (fun u => (y u).drop (n u)) := by
  let f := fun u i => (y u).drop i
  apply Fast.fold (a := f) b (a.congr fun u => (List.drop_zero ..).symm)
  · intro r
    obtain ⟨P,h⟩ := a.size r
    refine ⟨P,fun u e i _ => ?_⟩
    rw [show f u i = (y u).drop i from rfl,List.length_drop]
    exact (Nat.sub_le _ _).trans (h u e)
  · apply (Advance.state (fun _ => ()) x n f).tail.congr
    intro v
    simp [f]

theorem Writes.firstBit (a : Writes x y) :
    Writes x (fun u => (y u).take 1) := by
  apply ((a.inspect Option.isSome).guard (a.inspect (fun o => o.getD false))
    (Writes.fixed _ [])).congr
  intro u
  cases y u <;> rfl

theorem Writes.take (a : Writes x y) (b : Num x n) :
    Writes x (fun u => (y u).take (n u)) := by
  let f := fun u i => (y u).take i
  apply Fast.fold (a := f) b (Fast.const _ _ [])
  · intro r
    obtain ⟨P,h⟩ := a.size r
    exact ⟨P,fun u e i _ => (show (f u i).length ≤ (y u).length by simp [f]).trans (h u e)⟩
  · have src := Advance.source (fun _ => ()) x n f
    have i := Advance.index (fun _ => ()) x n f
    have t := ((a.via Sigma.fst src).drop i).firstBit
    apply ((Advance.state (fun _ => ()) x n f).append t).congr
    intro v
    simp [f,List.take_add]

theorem Writes.bit (a : Writes x y) (b : Num x n) (c : Bool) :
    Test x (fun u => (y u)[n u]? = some c) := by
  refine ⟨_,(a.drop b).inspect (fun o => decide (o = some c)),fun u => ?_⟩
  simp [List.head?_eq_getElem?]

theorem Num.repeat (b : Num x n) (c : Bool) :
    Writes x (fun u => List.replicate (n u) c) := by
  apply (Fast.map b (fun _ => c)).congr
  intro u
  simp [unary]

end CubicHP.Ratio.Cost
