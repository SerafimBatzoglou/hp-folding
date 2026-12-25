module

public import SquareFold.DirectedRoutes

/-! The directed pending lists admit unit advances. Distances
one and two must be exact. Every endpoint is selected. -/
@[expose] public section
namespace SquareFold.Directed
open Replay (Gaps span)
open Drawing (Size)

inductive Strand : Gaps → ℤ → (ℤ → Prop) → Prop where
  | nil {M : ℤ → Prop} (start : M 0) : Strand [] 0 M
  | step {n a d : ℤ} {xs : Gaps} {M : ℤ → Prop}
      (start : M 0) (pos : 0 < n) (size : Size n.natAbs a)
      (tail : Strand xs d (fun i => M (a+i))) : Strand (n::xs) (a+d) M

namespace Strand
variable {xs ys : Gaps} {d e : ℤ} {M N : ℤ → Prop}

theorem first (h : Strand xs d M) : M 0 := by cases h <;> assumption

theorem last (h : Strand xs d M) : M d := by
  induction h with
  | nil a => exact a
  | step _ _ _ _ ih => exact ih

theorem size (h : Strand xs d M) : Size (span xs) d := by
  induction h with
  | nil => exact ⟨le_rfl,rfl,fun _ => rfl⟩
  | @step n a d xs M _ _ b _ ih =>
    rw [show span (n::xs)=n.natAbs+span xs from rfl]
    obtain ⟨x,y,z⟩ := b
    obtain ⟨u,v,w⟩ := ih
    exact ⟨by omega,by omega,fun _ => by omega⟩

theorem len (h : Strand xs d M) : 0 ≤ d := by have := h.size.lower; omega

theorem nonempty (h : Strand xs d M) (l : 0 < xs.length) : 1 ≤ span xs := by
  cases h with
  | nil => contradiction
  | @step n _ _ xs =>
    rw [show span (n::xs)=n.natAbs+span xs from rfl]
    omega

theorem split (h : Strand xs d M) (i : ℕ) :
    ∃ u v, d=u+v ∧ Strand (xs.take i) u M ∧ Strand (xs.drop i) v (fun j => M (u+j)) := by
  induction h generalizing i with
  | nil m => exact ⟨0,0,rfl,by simpa using nil m,by simpa using nil m⟩
  | @step n a d xs M start pos sm tail ih =>
    cases i with
    | zero =>
      exact ⟨0,a+d,(zero_add _).symm,.nil start,
        by simpa only [List.drop_zero,zero_add] using step start pos sm tail⟩
    | succ i =>
      obtain ⟨p,q,c,u,v⟩ := ih i
      refine ⟨a+p,q,by omega,?_,?_⟩
      · rw [List.take_succ_cons]
        exact .step start pos sm u
      rw [List.drop_succ_cons]
      simpa only [add_assoc] using v

theorem append (h : Strand xs d M) (t : Strand ys e (fun i => M (d+i))) :
    Strand (xs++ys) (d+e) M := by
  induction h with
  | nil => simpa only [List.nil_append,zero_add] using t
  | step start pos sm _ ih =>
    rw [List.cons_append,add_assoc]
    apply step start pos sm
    exact ih (by simpa only [add_assoc] using t)

theorem map (h : Strand xs d M) (f : ∀ i, 0 ≤ i → i ≤ d → M i → N i) : Strand xs d N := by
  induction h generalizing N with
  | nil v => exact .nil (f 0 le_rfl le_rfl v)
  | @step n a d xs M start pos sm tail ih =>
    have := sm.lower
    have := tail.len
    exact .step (f _ le_rfl (by omega) start) pos sm (ih fun j l r => f _ (by omega) (by omega))

theorem from_chain (h : Drawing.Chain xs d M) (p : ∀ v ∈ xs, 0 < v) : Strand xs d M := by
  induction h with
  | nil m => exact .nil m
  | step a _ b _ _ ih =>
    exact .step a (p _ List.mem_cons_self) b (ih fun _ i => p _ (List.mem_cons_of_mem _ i))

end Strand
end SquareFold.Directed
