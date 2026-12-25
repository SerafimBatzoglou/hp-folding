module
public import TriAPX.MaskPairs

/-! Polynomial tests for membership, rank and the size of the
increasing matching coded by a pair of binary words. -/
@[expose] public section
namespace TriAPX.Program
open CubicHP.Machine CubicHP.Machine.Stack CubicHP.Amplify Finset Code

structure MatchTime {U R : Type} (k : U → R) (x : U → Tape)
    {n : U → ℕ} (a b : ∀ u, Mask (n u)) : Prop where
  len : Count k x n
  first : Count k x (fun u => serial (a u))
  second : Count k x (fun u => serial (b u))

variable {U V R : Type} {k : U → R} {x : U → Tape} {n i : U → ℕ}
variable {a b : ∀ u, Mask (n u)}

theorem hasBit (h : Count k x n) (s : Count k x (fun u => serial (a u))) (j : Count k x i) :
    Check k x (fun u => i u ∈ ones (a u)) :=
  ((Check.lt j h).and (Check.eq (atDigit (f := a) (by decide) h j s) (.const _ _ 1))).iff
    fun _ => by rw [ones,mem_filter,mem_range]

theorem bitRank (h : Count k x n) (s : Count k x (fun u => serial (a u))) (j : Count k x i) :
    Count k x (fun u => Code.rank (ones (a u)) (i u)) := by
  have e := tally h (fun u t => if t.val ∈ ones (a u) ∧ t.val < i u then 1 else 0)
    (fun _ f _ t src idx =>
      ((hasBit (a := fun w => a (f w)) (Pins.count_from h src) (Pins.count_from s src) idx).and
        (Check.lt idx (Pins.count_from j src))).select (.const _ _ 1) (.const _ _ 0))
  apply e.congr
  intro u
  rw [Fin.sum_univ_eq_sum_range (fun t => if t ∈ ones (a u) ∧ t < i u then 1 else 0),
    ←card_filter,Code.rank]
  congr 1
  ext t
  simp [ones,and_assoc]

namespace MatchTime
variable (h : MatchTime k x a b)
include h

theorem pull {f : V → U} {z : V → Tape}
    (src : Fast (fun w => k (f w)) z (fun w => x (f w))) :
    MatchTime (fun w => k (f w)) z (fun w => a (f w)) (fun w => b (f w)) :=
  ⟨Pins.count_from h.len src,Pins.count_from h.first src,Pins.count_from h.second src⟩

theorem mem {j : U → ℕ} (c : Count k x i) (d : Count k x j) :
    Check k x (fun u => (i u,j u) ∈ matchesOf (a u) (b u)) :=
  (((hasBit (a := a) h.len h.first c).and (hasBit (a := b) h.len h.second d)).and
    (Check.eq (bitRank (a := a) h.len h.first c) (bitRank (a := b) h.len h.second d))).iff
      fun _ => by rw [matchesOf,pairUp,mem_filter,mem_product]

theorem size : Count k x (fun u => (matchesOf (a u) (b u)).card) := by
  have t := tally h.len (fun u i => ∑ j : Fin (n u),
    if (i.val,j.val) ∈ matchesOf (a u) (b u) then 1 else 0) (by
      intro W f z i src idx
      have e := h.pull src
      apply tally e.len (fun w j =>
        if ((i w).val,j.val) ∈ matchesOf (a (f w)) (b (f w)) then 1 else 0)
      intro V g y j t k₀
      have l := Pins.count_from idx t
      have q₀ := (e.pull t).mem l k₀
      exact q₀.select (.const _ _ 1) (.const _ _ 0))
  exact t.congr fun u => match_sum (a u) (b u)

end MatchTime
end TriAPX.Program
