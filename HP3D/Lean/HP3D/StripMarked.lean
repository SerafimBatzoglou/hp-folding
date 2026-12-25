module

public import HP3D.StripRecover

/-! Align a Boolean eligibility mask with a shortened word. An extra block can be requested only at an eligible zero. Splitting such a marked word preserves its exact expansion and payment. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


namespace Detour.Library.Dense

inductive Marked : Flags → Flags → Flags → ℕ → Prop
  | nil : Marked [] [] [] 0
  | pass {b f w : Flags} {v : ℕ} (e x : Bool) (h : Marked b f w v) :
      Marked (e::b) (x::f) (x::w) v
  | take {b f w : Flags} {v i : ℕ} {l : List ℕ} (even : (i::l).length%2=0)
      (h : Marked b f w v) :
      Marked (true::b) (false::f) (zeros (size (i::l)+1)++false::w) (gross (i::l)+1+v)

namespace Marked
variable {b f w t u : Flags} {v : ℕ}

theorem same (e : b.length=f.length) : Marked b f f 0 := by
  induction b generalizing f with
  | nil => have t : f=[] := by simpa using e.symm
           subst f; exact .nil
  | cons a b ih =>
    cases f with
    | nil => simp at e
    | cons x f => exact .pass _ _ (ih (by simpa using e))

theorem join {a p q : Flags} {n : ℕ} (h : Marked a p q n) (r : Marked b f w v) :
    Marked (a++b) (p++f) (q++w) (n+v) := by
  induction h with
  | nil => simpa using r
  | pass e x _ ih => exact .pass e x ih
  | take g _ ih =>
    rw [List.cons_append,List.cons_append,List.append_assoc,List.cons_append,add_assoc]
    exact .take g ih

theorem cut (h : Marked (b++t) (f++u) w v) (d : b.length=f.length) :
    ∃ p q x y, w=p++q ∧ v=x+y ∧ Marked b f p x ∧ Marked t u q y := by
  induction b generalizing f w v with
  | nil =>
    have : f=[] := by simpa using d.symm
    subst f
    exact ⟨[],w,0,v,rfl,(zero_add _).symm,.nil,h⟩
  | cons e b ih =>
    cases f with
    | nil => simp at d
    | cons a f =>
      simp only [List.cons_append] at h
      simp only [List.length_cons,Nat.succ.injEq] at d
      cases h with
      | pass _ _ h =>
        obtain ⟨p,q,x,y,rfl,rfl,k,j⟩ := ih h d
        exact ⟨a::p,q,x,y,rfl,rfl,.pass e a k,j⟩
      | @take _ _ _ _ i l g h =>
        obtain ⟨p,q,x,y,rfl,rfl,k,j⟩ := ih h d
        exact ⟨zeros (size (i::l)+1)++false::p,q,_,_,by simp,by simp only [add_assoc],.take g k,j⟩

theorem interior (h : Marked b f w v) (x : true ∉ b) : w=f ∧ v=0 := by
  induction h with
  | nil => simp
  | pass _ _ _ ih =>
    obtain ⟨rfl,rfl⟩ := ih (fun p => x (List.mem_cons_of_mem _ p))
    exact ⟨rfl,rfl⟩
  | take => exact (x List.mem_cons_self).elim

theorem inflate (h : Marked b f w v) (a : Flags) : Inflate (a++f) (a++w) v := by
  induction h generalizing a with
  | nil => exact .stay _
  | pass _ x _ ih => simpa using ih (a++[x])
  | @take _ _ _ _ i l e _ ih =>
    have g := Inflate.add a e (ih [false])
    have m : 1 ≤ size (i::l) := by rw [size]; have := width i; omega
    rw [show size (i::l)+1=2+(size (i::l)-1) by omega,zeros_add,show zeros 2=[false,false] by rfl]
    simpa [initial] using g

end Marked
end Detour.Library.Dense

end HP3D.Profile.Runs.Strip
