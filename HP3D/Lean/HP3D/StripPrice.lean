module

public import HP3D.StripValue

/-! Match the integer strip prices, including the long-run correction for the ordinary strip, to the exact finite run histogram. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


inductive Kind where
  | steep
  | plain

namespace Kind
open Formula

def bid : Kind → Bid | .steep => .steep | .plain => .strip
def base : Kind → ℕ | .steep => 744 | .plain => 720
def gap : Kind → ℕ | .steep => 138 | .plain => 75
def change : Kind → ℕ | .steep => 145 | .plain => 112
def bonus : Kind → ℕ → ℕ | .steep => fun _ => 0 | .plain => stripGain

variable (k : Kind)

theorem small (m : ℕ) (h : m < 3) : k.bonus m=0 := by
  cases k <;> simp only [bonus,stripGain]
  omega

theorem price (i : Gen) (hi : i.Valid) :
    200*k.bid.money i =
      k.base*H i-k.gap*G i-k.change*R i+k.bonus (z i) := by
  obtain ⟨a,b,c,_⟩ := fields i hi
  have y : (field .strip).price i = stripGain (z i) := by
    change (((stripGain (z i)):ℤ):ℝ) = _
    exact Int.cast_natCast _
  cases k <;> simp only [base,bid,change,gap,bonus,Bid.money,Bid.form,Formula.read,
    add_price,sub_price,mul_price,a,b,c,y] <;> push_cast <;> ring

theorem inside_sum (l : List ℕ) :
    200*total l k.bid.money = k.base*(excess l:ℝ)+((l.map k.bonus).sum:ℕ) := by
  induction l with
  | nil => simp [total,excess]
  | cons m l ih =>
    rw [show total (m::l) k.bid.money = selected k.bid.money m + total l k.bid.money
      from List.sum_cons,show excess (m::l) = m-2+excess l by rfl,List.map_cons,List.sum_cons]
    by_cases h : 3 ≤ m
    · rw [mul_add,selected,ite_eq_left h,k.price (.run m) h]
      simp only [H,G,R,E,outside,inside,Pi.add_apply,z,
        Nat.cast_add,Nat.cast_sub (show 2 ≤ m by omega),Nat.cast_ofNat]
      linarith only [ih]
    simp [selected,h,show m-2=0 by omega,k.small m (by omega),ih]

def extra (a : Gaps) := ((sizes 1 a).map k.bonus).sum

theorem money (a : Gaps) :
    200*income k.bid.money a =
      k.base*(a.length:ℝ)-k.gap*(positives a:ℝ)-
      k.change*((sizes 1 a).countP nonsingle:ℝ)+k.extra a := by
  have x := k.price .gap trivial
  have y := k.price .plain trivial
  have v := k.price .streak trivial
  simp only [H,G,R,E,Pi.add_apply,outside,inside,z,k.small 0 (by decide),
    k.small 1 (by decide),k.small 2 (by decide),Nat.cast_zero] at x y v
  rw [← Runs.mass a]
  simp only [Nat.cast_add,income,extra]
  linarith only [k.inside_sum (sizes 1 a),congrArg (· * (positives a:ℝ)) x,
    congrArg (· * ((sizes 1 a).countP nonsingle-(requests true (sizes 1 a):ℝ))) y,
    congrArg (· * (requests true (sizes 1 a):ℝ)) v]

end Kind

end HP3D.Profile.Runs.Strip
