module

public import HP3D.SkewPhases

/-! Translate the weighted run generator into the skew count expression on the exact finite input. -/
@[expose] public section
namespace HP3D.Profile.Runs.Skew
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


noncomputable section
open Formula

theorem price (i : Gen) (hi : i.Valid) :
    128*Bid.skew.money i =
      543*(H i-G i)+270*R i+15*(R i-T i)-208*F i := by
  obtain ⟨a,b,c,d,e,_⟩ := fields i hi
  simp only [Bid.money,Bid.form,Formula.read,add_price,sub_price,mul_price,a,b,c,d,e]
  push_cast
  ring

theorem inside_sum (l : List ℕ) :
    128*total l Bid.skew.money = 543*(excess l:ℝ)-15*l.countP active := by
  induction l with
  | nil => simp [total,excess]
  | cons m l ih =>
    rw [show total (m::l) Bid.skew.money = selected Bid.skew.money m + total l Bid.skew.money
      from List.sum_cons,show excess (m::l) = m-2+excess l by rfl,List.countP_cons]
    by_cases h : 3 ≤ m
    · rw [mul_add,selected,ite_eq_left h,price (.run m) h]
      simp only [active,decide_eq_true_eq,h,ite_true,H,G,R,E,T,F,outside,inside,Pi.add_apply,
        Nat.cast_add,Nat.cast_one,Nat.cast_sub (show 2 ≤ m by omega),Nat.cast_ofNat]
      linarith only [ih]
    simp [selected,h,active,show m-2=0 by omega,ih]

def chain (l : List ℕ) := excess l+l.countP nonsingle

theorem money (a : Gaps) :
    128*income Bid.skew.money a =
      543*(chain (sizes 1 a):ℝ)+285*(sizes 1 a).countP nonsingle-
        15*(sizes 1 a).countP active-208*requests true (sizes 1 a) := by
  have x := price .gap trivial
  have y := price .plain trivial
  have z := price .streak trivial
  norm_num [H,G,R,E,T,F,outside,inside] at x y z
  unfold income chain
  rw [Nat.cast_add]
  linarith only [inside_sum (sizes 1 a),
    congrArg (· * (positives a:ℝ)) x,
    congrArg (· * ((sizes 1 a).countP nonsingle-(requests true (sizes 1 a):ℝ))) y,
    congrArg (· * (requests true (sizes 1 a):ℝ)) z]

theorem exact_chain (a : Gaps) : chain (sizes 1 a)+positives a=a.length := by
  unfold chain
  have := mass a
  omega

end

end HP3D.Profile.Runs.Skew
