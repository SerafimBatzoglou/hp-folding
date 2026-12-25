module

public import SquareFold.DrawingSigned

/-! Semantics of the gap lists. A negative entry certifies the
letter immediately before the destination, in that arm's own
direction. Nothing else is assumed about skipped sites. -/
@[expose] public section
namespace SquareFold.Drawing
open Replay (span Gaps)

inductive Chain : Gaps → ℤ → (ℤ → Prop) → Prop where
  | nil {A : ℤ → Prop} (start : A 0) : Chain [] 0 A
  | step {n d a : ℤ} {xs : Gaps} {A : ℤ → Prop}
      (start : A 0) (min : 2 ≤ n.natAbs) (size : Size n.natAbs a)
      (mark : n < 0 → A (a-1)) (tail : Chain xs d (fun i => A (a+i))) :
      Chain (n::xs) (a+d) A

namespace Chain
variable {xs ys : Gaps} {d e : ℤ} {A : ℤ → Prop}

theorem first (h : Chain xs d A) : A 0 := by cases h <;> assumption

theorem last (h : Chain xs d A) : A d := by
  induction h with
  | nil m => exact m
  | step _ _ _ _ _ ih => exact ih

theorem minimum (h : Chain xs d A) : 2*xs.length ≤ span xs := by
  induction h with
  | nil => exact le_rfl
  | step _ _ _ _ _ ih =>
    simp only [List.length_cons,span,List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem sizes (h : Chain xs d A) : Size (span xs) d := by
  induction h with
  | nil => exact ⟨le_refl _,rfl,fun _ => rfl⟩
  | @step n d a xs A start min size mark tail ih =>
    rw [show span (n::xs)=n.natAbs+span xs from rfl]
    obtain ⟨u,v,w⟩ := ih
    obtain ⟨x,y,z⟩ := size
    exact ⟨by omega,by omega,by intro; omega⟩

theorem len (h : Chain xs d A) : 0 ≤ d := by have := h.sizes.lower; omega

theorem split (h : Chain xs d A) (i : ℕ) :
    ∃ u v, d=u+v ∧ Chain (xs.take i) u A ∧ Chain (xs.drop i) v (fun j => A (u+j)) := by
  induction h generalizing i with
  | nil m =>
    exact ⟨0,0,rfl,by simpa using nil m,by simpa using nil m⟩
  | @step n d a xs A start min size mark tail ih =>
    cases i with
    | zero =>
      exact ⟨0,a+d,(zero_add _).symm,.nil start,
        by simpa only [List.drop_zero,zero_add] using step start min size mark tail⟩
    | succ i =>
      obtain ⟨p,q,c,u,v⟩ := ih i
      refine ⟨a+p,q,by omega,?_,?_⟩
      · rw [List.take_succ_cons]
        exact .step start min size mark u
      rw [List.drop_succ_cons]
      simpa only [add_assoc] using v

theorem append (h : Chain xs d A) (t : Chain ys e (fun i => A (d+i))) :
    Chain (xs++ys) (d+e) A := by
  induction h with
  | nil => simpa only [List.nil_append,zero_add] using t
  | step start min size mark _ ih =>
    rw [List.cons_append,add_assoc]
    apply step start min size mark
    apply ih
    simpa only [add_assoc] using t

theorem back_mark (h : Chain xs d A) (nonempty : 0 < xs.length) (b : xs.getLastD 0 < 0) :
    A (d-1) := by
  induction h with
  | nil => simp at nonempty
  | @step n d a xs A _ _ _ mark tail ih =>
    cases xs with
    | nil =>
      have z : d=0 := by cases tail; rfl
      rw [z,add_zero]
      exact mark (by simpa using b)
    | cons m ys =>
      rw [show a+d-1=a+(d-1) by omega]
      apply ih (by simp)
      rwa [show (n::m::ys).getLastD 0 = (m::ys).getLastD 0 from rfl] at b

theorem front_mark (h : Chain xs d A) (b : xs.headD 0 = -2) : A 1 := by
  cases h with
  | nil => simp at b
  | @step n _ a _ _ _ _ size mark _ =>
    rw [List.headD_cons] at b
    subst n
    have q : a=2 := size.exactSmall (by decide)
    subst a
    exact mark (by decide)

end Chain
end SquareFold.Drawing
