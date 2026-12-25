module

public import HP3D.StripSixCharge

/-! The charge covers the two different affine offers simultaneously, with no preprocessing of short runs. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


namespace Detour.Library.Six

namespace Tariff
variable (q : Tariff)

theorem covers (f : Flags) (n : ℕ) :
    q.charge f + q.a*n + q.ahead n f -
      (if n≠0 ∧ f.head?=some true then q.b else 0) ≤ tally n f := by
  induction f generalizing n with
  | nil =>
    have h := mul_le_mul_of_nonneg_right q.hi (Int.natCast_nonneg n)
    simpa [charge,Affine.hits,ahead,tally] using h
  | cons x f ih =>
    cases x
    · rw [add_zero,ahead,tally]
      have h := ih (n+1)
      simp only [Nat.succ_ne_zero,ne_eq,not_false_eq_true,true_and,Int.natCast_succ,
        mul_add,mul_one] at h
      simp only [List.head?_cons,Option.some.injEq,Bool.false_eq_true,and_false,ite_false]
      omega
    rw [add_one,ahead,tally]
    have h := ih 0
    simp only [ne_eq,not_true_eq_false,false_and,ite_false,Int.natCast_zero,
      mul_zero,_root_.add_zero,sub_zero] at h
    have u := q.ok n
    simp only [List.head?_cons,and_true,Int.natCast_add,refund]
    by_cases e : n=0
    · subst n
      simp [closed,h]
    rw [ite_eq_left e]
    split <;> omega

theorem bill (f : Flags) : q.charge f ≤ due f := by
  have k : 0 ≤ q.ahead 0 f := by
    have h0 (n : ℕ) : q.ahead n f = 0 ∨ q.ahead n f = q.b-q.a ∨
        q.ahead n f = q.b-q.a*2 := by
      induction f generalizing n with
      | nil => exact .inl rfl
      | cons x f ih =>
        cases x
        · exact ih (n+1)
        rw [ahead,refund]
        split
        · rename_i e
          rcases e with rfl|rfl <;> simp
        exact .inl rfl
    have h1 := q.ok 1
    have h2 := q.ok 2
    norm_num [closed] at h1 h2
    have := h0 0
    omega
  have h := q.covers f 0
  simp only [ne_eq,not_true_eq_false,false_and,ite_false,Int.natCast_zero,
    mul_zero,_root_.add_zero,sub_zero] at h
  unfold due
  omega

end Tariff

open Affine

theorem ones (f : Flags) : Affine.hits g5 f = f.count true := by
  induction f with
  | nil => rfl
  | cons x f ih => cases x <;> simp [Affine.hits,probe,g5,ih,add_comm]

theorem prices (f : Flags) :
    32*(invoice 36).raw f ≤ 1280*(f.length:ℤ)+480*f.count true+due f ∧
    5*(invoice 37).raw f ≤ 1280*(f.length:ℤ)+480*f.count true+due f := by
  have x := first.bill f
  have y := second.bill f
  simp only [Invoice.raw,invoice,Affine.total,Tariff.charge,first,second,ones] at x y ⊢
  constructor <;> linarith only [x,y]

def Enough := ∃ D K : ℕ, ∀ f : Flags, ∃ v,
  Offered D f v ∧ 1760*f.length+due f ≤ 240*v+K

theorem Enough.both (e : Enough) : Paid 36 ∧ Paid 37 := by
  obtain ⟨D,K,s⟩ := e
  constructor
  · refine ⟨D,K,fun f => ?_⟩
    obtain ⟨v,q,h⟩ := s f
    refine ⟨v,q,?_⟩
    rw [Invoice.ask,show (invoice 36).d=15 by rfl]
    have := (prices f).1
    omega
  refine ⟨D,K,fun f => ?_⟩
  obtain ⟨v,q,h⟩ := s f
  refine ⟨v,q,?_⟩
  rw [Invoice.ask,show (invoice 37).d=96 by rfl]
  have := (prices f).2
  omega

end Detour.Library.Six

end HP3D.Profile.Runs.Strip
