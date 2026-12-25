module

public import HP3D.ReturnBoard

/-! A cut and a concatenation affect just the two meeting runs. This applies even when the two pieces lie inside a single very long run. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace Columns

def span (a : Gaps) := emitted (sizes 1 a)
def good (k : ℕ) (a : Gaps) := slots k (sizes 1 a)

theorem head (a : Gaps) : ∃ m l, ∀ x, sizes x a = (x+m)::l := by
  induction a with
  | nil => exact ⟨0,[],fun _ => rfl⟩
  | cons k a ih =>
    obtain ⟨m,l,h⟩ := ih
    by_cases z : k = 0
    · exact ⟨m+1,l,fun x => by simp only [sizes,z,ite_true,h,
        show x+1+m=x+(m+1) by omega]⟩
    exact ⟨0,sizes 1 a,fun x => by simp [sizes,z]⟩

theorem last (a : Gaps) (x : ℕ) (p : 0 < x) :
    ∃ u y, 0 < y ∧ sizes x a = u ++ [y] ∧ ∀ b, sizes x (a++b) = u ++ sizes y b := by
  induction a generalizing x with
  | nil => exact ⟨[],x,p,rfl,fun _ => rfl⟩
  | cons k a ih =>
    by_cases z : k = 0
    · obtain ⟨u,y,h,e,r⟩ := ih (x+1) (by omega)
      exact ⟨u,y,h,by simp [sizes,z,e],fun b => by simp [sizes,z,r]⟩
    obtain ⟨u,y,h,e,r⟩ := ih 1 (by decide)
    exact ⟨x::u,y,h,by simp [sizes,z,e],fun b => by simp [sizes,z,r]⟩

theorem splice (a b : Gaps) : ∃ u v x y, 0 < x ∧
    sizes 1 a = u ++ [x] ∧ sizes 1 b = (1+y)::v ∧ sizes 1 (a++b) = u ++ (x+y)::v := by
  obtain ⟨y,v,s⟩ := head b
  obtain ⟨u,x,h,g,f⟩ := last a 1 (by decide)
  exact ⟨u,v,x,y,h,g,s _,by rw [f,s]⟩

theorem increasing (x y : ℕ) (e : x ≤ y) : width x ≤ width y := by
  unfold width columns
  split_ifs <;> omega

theorem step (x : ℕ) : width (x+1) ≤ width x + 2 := by
  unfold width columns
  split_ifs <;> omega

theorem rounded (x : ℕ) : x ≤ 3*width x + 2 ∧ 3*width x ≤ x+3 := by
  unfold width columns
  split_ifs <;> omega

theorem joint (x y : ℕ) :
    width (x+y) ≤ width x + width (1+y) + 2 ∧
    width x + width (1+y) ≤ width (x+y) + 3 := by
  have := rounded x
  have := rounded (1+y)
  have := rounded (x+y)
  omega

theorem glue (a b : Gaps) (k : ℕ) :
    span (a++b) ≤ span a + span b + 2 ∧ span a + span b ≤ span (a++b) + 3 ∧
    good k a + good k b ≤ good k (a++b) + 3 := by
  obtain ⟨u,v,x,y,_,j,h,e⟩ := splice a b
  have := joint x y
  simp only [span,good,emitted,slots,e,j,h,List.map_append,List.map_cons,List.map_nil,
    List.sum_append,List.sum_cons,List.sum_nil]
  omega

theorem extend (a : Gaps) (k : ℕ) : span (a ++ [k]) ≤ span a + 2 := by
  have := (glue a [k] 2).1
  rw [show span [k] = 0 by
    by_cases z : k = 0 <;> simp [span,sizes,z,emitted,width]] at this
  omega

theorem ceiling (a : Gaps) : span a ≤ a.length := by
  have u (x : ℕ) (h : 0 < x) : width x + 1 ≤ x := by
    unfold width columns
    split_ifs <;> omega
  have e (l : List ℕ) (h : ∀ x ∈ l, 0 < x) : emitted l + l.length ≤ l.sum := by
    unfold emitted
    induction l with
    | nil => simp
    | cons x l ih =>
      have := u x (h x List.mem_cons_self)
      specialize ih fun i a => h i (List.mem_cons_of_mem _ a)
      simp only [List.map_cons,List.length_cons,List.sum_cons]; omega
  have := e _ (all_pos a 1 (by decide))
  rw [size_count,sum_sizes] at this
  unfold span
  omega

end Columns

end
end HP3D.Profile.Runs
