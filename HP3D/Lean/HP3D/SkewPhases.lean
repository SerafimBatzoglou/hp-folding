module

public import HP3D.SkewPattern

/-! Try both phases of alternating shortened ends. At each retained run transfer just two bits across the boundary, including the size-two streak bit. -/
@[expose] public section
namespace HP3D.Profile.Runs.Skew
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


theorem first (a : Bool) (m : ℕ) (l : List Bool) :
    near a (piece true m++l) =
      (a && live m).toNat+(two m).toNat+near (two m) l := by
  have g : (live m && two m) = two m := by by_cases e : m=2 <;> simp [live,two,e]
  rw [piece,ite_eq_left rfl,ribbon_near,g]
  by_cases e : m=2
  · right; subst m; rfl
  left; simp [two,e]

theorem last (a : Bool) (m : ℕ) (l : List Bool) :
    near a (piece false m++l) =
      (a && two m).toNat+(two m).toNat+near (live m) l := by
  have g : (two m && live m) = two m := by by_cases e : m=2 <;> simp [live,two,e]
  rw [piece,ite_eq_right Bool.false_ne_true,ribbon_near,g]
  by_cases e : m=2
  · right; subst m; rfl
  left; simp [two,e]

theorem step (a b : Bool) {m : ℕ} (h : 2 ≤ m) :
    577*((live m).toNat+(two m).toNat) + 192*(!live m).toNat ≤
      386+15*(active m).toNat+208*(ask (!b) m).toNat+
      192*((a && live m).toNat+(b && two m).toNat+2*(two m).toNat+(!a).toNat) := by
  by_cases y : m=2
  · subst m; cases a <;> cases b <;> decide
  have g : 3 ≤ m := by omega
  cases a <;> cases b <;> by_cases z : m%2=1 <;> norm_num [live,two,active,ask,g,y,z]

theorem phases (l : List ℕ) (a b : Bool) :
    577*holes (pattern true l) ≤
      386*l.countP nonsingle+15*l.countP active+208*requests (!b) l+
      192*(near a (pattern true l)+near b (pattern false l)+(!a).toNat) := by
  induction l generalizing a b with
  | nil => simp [pattern,holes]
  | cons m l ih =>
    rw [pattern,pattern,List.countP_cons,List.countP_cons,requests,nextBit]
    by_cases e : nonsingle m
    · have t : 2 ≤ m := of_decide_eq_true e
      have z : active m = !two m := by
        by_cases y : m=2
        · subst m; rfl
        simp [active,two,y,show 3 ≤ m by omega]
      rw [ite_eq_left e,ite_eq_left e,ite_eq_left e,ite_eq_left e,holes_append,(shape ..).2,first,last,z]
      have d := step a b t
      rw [z] at d
      specialize ih (live m) (two m)
      have q (x : Bool) : x.toNat = if x then 1 else 0 := by cases x <;> rfl
      simp only [Bool.not_true,Bool.not_false,(both_eq l false true).2]
      simp only [q] at ih d ⊢
      omega
    have z : m < 2 := by simpa [nonsingle] using e
    simpa [e,active,ask,show ¬3 ≤ m by omega,show m≠2 by omega] using ih a b

end HP3D.Profile.Runs.Skew
