module

public import HP3D.SkewTriple

/-! Fill arbitrarily long ribbons by adjoining a full pair at the full end. This preserves both designated endpoints. -/
@[expose] public section
namespace HP3D.Profile.Runs.Skew
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


theorem ribbon_fill (n : ℕ) (z X : ℤ) (a b : Bool) (e : n=0 ∨ a=false ∨ b=false) :
    Filled (area (ribbon n a b) z X) (foot z X (top a)) (foot z (X+n+1) (top b))
      (height a + height b + 2*n) := by
  induction n using Nat.twoStepInduction generalizing X with
  | zero => simpa [ribbon] using pair z X a b
  | one =>
    rcases e with g|rfl|rfl
    · omega
    · rw [show X+((1:ℕ):ℤ)+1=X+2 by omega,show height false+height b+2*1=height b+4 by
        rw [show height false=2 from rfl]; omega]
      exact back ..
    rw [show X+((1:ℕ):ℤ)+1=X+2 by omega]
    exact front ..
  | more n ih _ =>
    rcases e with g|rfl|rfl
    · omega
    · have e : ribbon (n+2) false b = [false,false]++ribbon n false b := by
        simp [ribbon,List.replicate_succ]
      rw [e,area_append,show X+([false,false].length:ℤ)=X+2 by simp]
      have u := (pair z X false false).concat (ih (X+2) (.inr (.inl rfl)))
        (by rw [show X+2=X+1+1 by omega]; exact neighbor ..)
        (area_apart (by simp))
      rw [show X+2+n+1=X+((n+2:ℕ):ℤ)+1 by omega,
        show height false+height false+(height false+height b+2*n)=
          height false+height b+2*(n+2) by rw [show height false=2 from rfl]; omega] at u
      exact u
    have e : ribbon (n+2) a false = ribbon n a false++[false,false] := by
      simp [ribbon,List.replicate_succ']
    rw [e,area_append,ribbon_size]
    have u := (ih X (.inr (.inr rfl))).concat
      (pair z (X+((n+2:ℕ):ℤ)) false false)
      (by rw [show X+((n+2:ℕ):ℤ)=X+n+1+1 by omega]; exact neighbor ..)
      (area_apart (by rw [ribbon_size]))
    rw [show height a+height false+2*n+(height false+height false)=
      height a+height false+2*(n+2) by rw [show height false=2 from rfl]; omega] at u
    exact u

def left (r : Bool) (m : ℕ) := if r then live m else two m
def right (r : Bool) (m : ℕ) := if r then two m else live m

theorem piece_fill (r : Bool) {m : ℕ} (h : 2 ≤ m) (z X : ℤ) :
    Filled (area (piece r m) z X) (foot z X (top (left r m)))
      (foot z (X+width m-1) (top (right r m))) m := by
  have e : middle m=0 ∨ left r m=false ∨ right r m=false := by
    by_cases d : m=2
    · left; subst m; rfl
    cases r <;> simp [left,right,two,d]
  have g : height (left r m)+height (right r m)+2*middle m=m := by
    have g (a : Bool) : height a+a.toNat=2 := by cases a <;> decide
    have y := count r h
    rw [(shape ..).1,(shape ..).2] at y
    cases r <;> simp only [left,right,Bool.false_eq_true,ite_true,ite_false] <;>
      have := g (two m) <;> have := g (live m) <;> omega
  have u := ribbon_fill _ z X _ _ e
  rw [g,show X+middle m+1=X+width m-1 by
    simp only [width,nonsingle,decide_eq_true_eq,h,ite_true]; omega] at u
  cases r <;> exact u

end HP3D.Profile.Runs.Skew
