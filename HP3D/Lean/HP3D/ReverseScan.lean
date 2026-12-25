module

public import HP3D.Retrace

/-! Reading the reversed full gap list reproduces the other
greedy matching, even on alternating components crossing a cut. -/
@[expose] public section
namespace HP3D.Scan

variable {a : Gaps} {i : ℕ}

theorem gap_rev (h : i < a.length) : gap a.reverse i = gap a (a.length-1-i) := by
  simp only [gap,List.getElem?_reverse h]

theorem legal_rev (h : i+1 < a.length) :
    legal a.reverse i ↔ legal a (a.length-1-(i+1)) := by
  rw [legal,legal,gap_rev h,gap_rev (by omega : i < a.length),
    show a.length-1-(i+1)+1 = a.length-1-i by omega]
  tauto

theorem left_rev (h : i ≤ a.length) : left a.reverse i = right a (a.length-i) := by
  induction i with
  | zero => rw [Nat.sub_zero,left,right,dite_eq_right (by omega)]
  | succ i ih =>
    rcases h.eq_or_lt with e|e
    · have u : ¬legal a.reverse i := by
        intro g
        have := legal_bound g
        rw [List.length_reverse] at this; omega
      rw [show a.length-(i+1) = 0 by omega,(right_ok a).zero]
      simp [left,u]
    apply Bool.eq_iff_iff.mpr
    rw [left_eq,show a.length-(i+1) = a.length-1-(i+1)+1 by omega,right_eq,
      legal_rev e,ih (by omega),show a.length-1-(i+1)+2 = a.length-i by omega]

theorem right_rev (h : i ≤ a.length) : right a.reverse i = left a (a.length-i) := by
  have e := left_rev (a:=a.reverse) (i:=a.length-i) (by simp)
  rw [List.reverse_reverse,List.length_reverse,show a.length-(a.length-i) = i by omega] at e
  exact e.symm

def Label.reverse (b : Label) : Label := ⟨b.kind,b.br,b.bl,b.fr,b.fl⟩

theorem mark_rev (h : i < a.length) :
    mark a.reverse i = (mark a (a.length-1-i)).reverse := by
  rw [mark,gap_rev h,left_rev h.le,left_rev h,right_rev h.le,right_rev h,mark,Label.reverse]
  rw [show a.length-1-i+1 = a.length-i by omega,show a.length-1-i = a.length-(i+1) by omega]

theorem used_rev (h : i < a.length) :
    used (left a.reverse) i = used (right a) (a.length-1-i) := by
  rw [used,used,left_rev h.le,left_rev h,show a.length-1-i+1 = a.length-i by omega,
    show a.length-1-i = a.length-(i+1) by omega,Bool.or_comm]

end HP3D.Scan

namespace HP3D.Profile
open Scan

def opposite (f : Test) : Test := fun a i => f a.reverse (a.length-1-i)
def oriented (b : Bool) (f : Test) := if b then opposite f else f

variable {a : Gaps} {i : ℕ}

theorem opposite_get (h : i < a.length) : gap a.reverse (a.length-1-i) = gap a i := by
  rw [gap_rev (by omega),show a.length-1-(a.length-1-i) = i by omega]

theorem opposite_used (h : i < a.length) :
    used (Scan.left a.reverse) (a.length-1-i) = used (Scan.right a) i := by
  rw [used_rev (by omega),show a.length-1-(a.length-1-i) = i by omega]

theorem Avg.on_input {L : Limit} {f g : Observable} {v : ℝ} (u : Avg L f v)
    (e : ∀ a i, i < a.length → f a i = g a i) : Avg L g v := by
  apply (show Filter.Tendsto _ _ _ from u).congr'
  apply Filter.Eventually.of_forall
  intro t
  unfold average
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  apply e
  have : t.s+t.len ≤ t.a.length := t.fits
  omega

namespace Limit
variable (L : Limit)

theorem changed_test {f g : Test} (e : ∀ a i, i < a.length → f a i = g a i) :
    L.rate f = L.rate g :=
  (Avg.test L f).unique ((Avg.test L g).on_input fun a i h => by rw [indicator,indicator,e a i h])

theorem same_positive : L.rate (opposite positive) = L.rate positive := by
  apply L.changed_test
  intro a i h
  simp only [opposite,positive,opposite_get h]

theorem same_miss (b : Bool) : L.rate (oriented b missed) = L.rate missed := by
  cases b
  · rfl
  refine Eq.trans ?_ (Joint.same_missed L).symm
  apply L.changed_test
  intro a i h
  simp only [oriented,ite_true,opposite,missed,backwardsMiss,miss,opposite_get h,opposite_used h]

theorem same_matched : L.rate (opposite matched) = L.rate matched := by
  refine Eq.trans ?_ (Joint.same L).symm
  apply L.changed_test
  intro a i h
  simp only [opposite,matched,backward,long,opposite_get h,opposite_used h]

theorem same_reserved (b : Bool) :
    L.rate (oriented b reserved) = L.rate positive + L.rate matched := by
  cases b
  · exact L.reserved_eq
  let v : Observable := fun a i => -debt a.reverse (a.length-i)
  have u := Avg.cancel L v 1 (by intro a i; unfold v debt; split_ifs <;> norm_num)
  have q := ((Avg.test L (opposite positive)).add (Avg.test L (opposite matched))).add u
  rw [add_zero,L.same_positive,L.same_matched] at q
  apply (Avg.test L (oriented true reserved)).unique
  apply q.on_input
  intro a i h
  have f (t : Test) : indicator (opposite t) a i =
      indicator t a.reverse (a.length-1-i) := rfl
  rw [oriented,ite_eq_left rfl,f,f,f,debt_step]
  unfold v
  rw [show a.length-1-i+1 = a.length-i by omega,show a.length-1-i = a.length-(i+1) by omega]
  ring

end Limit
end HP3D.Profile
