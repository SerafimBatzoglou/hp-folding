module

public import CubicHP.StackRational

/-! Uniformly realize canonical requests, reciprocal coordinates, precision and both exponentials. -/
@[expose] public section
namespace CubicHP.Machine.Stack

open Ratios NPComplete.CookLevin Threshold

theorem Fraction.encode {U : Type} {x : U → Tape} {f : U → Factor}
    (h : Fraction x (fun u => (f u).val)) :
    Fast id x (fun u => request (f u)) := by
  obtain ⟨n,d,a,b,pos,e⟩ := h
  dsimp only at e
  have c := a.gcd b pos
  have g := fun u => Nat.gcd_pos_of_pos_right (n u) (pos u)
  have r : Count id x (fun u => (f u).val.num.toNat) := by
    apply (a.div c g).congr
    intro u
    rw [e u]
    exact (canonical _ _ (pos u)).1.symm
  have s : Count id x (fun u => (f u).val.den) := by
    apply (b.div c g).congr
    intro u
    rw [e u]
    exact (canonical _ _ (pos u)).2.symm
  exact r.binary.pair s.binary

theorem factor : Fraction request (fun r => r.val) := by
  refine ⟨_,_,numerator,denominator,fun r => r.val.den_pos,?_⟩
  intro u
  have pos := Rat.num_pos.mpr (zero_lt_one.trans u.property)
  rw [← Int.cast_natCast,Int.toNat_of_nonneg pos.le,Rat.num_div_den]

theorem coordinate (A : ℕ) : Fraction request (coord A) :=
  (Fraction.const request A).div (factor.sub (.one _) (fun u => u.property.le))
    (fun u => sub_pos.mpr u.property)

theorem precision_fast (A : ℕ) : Count id request (precision A) := (coordinate A).floor.succ

theorem levels_fast {U : Type} {x : U → Tape} {n : U → ℕ} (a : Count id x n)
    (q d A : ℕ) : Count id x (fun u => Ratios.levels q d A (n u)) := by
    have j := ((Count.const id x A).mul a.succ).succ
    have e : Count id x (fun u => exponent q d (tests A (n u+1))) :=
      (Count.const id x (4096+8*q*(10^50+192*d))).add ((Count.const _ _ 100).mul j)
    have p := e.pow2 (Count.of_key id x (fun u => 2^exponent q d (tests A (n u+1))))
    have z := p.pow2 (Count.of_key id x (fun u => 2^parameter q d (tests A (n u+1))))
    apply (Count.choose a.pos z (Count.const _ _ 0)).congr
    intro u
    cases n u <;> simp only [Ratios.levels,lt_self_iff_false,decide_false,Bool.false_eq_true,
      ite_false,Nat.succ_pos,decide_true,ite_true]
    rfl

end CubicHP.Machine.Stack
