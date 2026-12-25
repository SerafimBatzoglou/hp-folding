module

public import HP3D.StripStackPrice

/-! Extend every tail residue by two copies of layer 42. The old left and right interfaces stay in place and the payment covers the maximal possible slope of the long-run correction. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


namespace Detour.Library.Dense

theorem grow {l : List ℕ} (h : 42 ∈ l) :
    ∃ t : List ℕ, 42 ∈ t ∧ t.length=l.length+2 ∧ size t=size l+96 ∧
      gross t=gross l+506 ∧ ∀ i, next i t=next i l := by
  induction l with
  | nil => simp at h
  | cons j l ih =>
    rcases List.mem_cons.mp h with e | e
    · subst j
      obtain ⟨a,b,c⟩ := kernel_row
      refine ⟨42::42::42::l,List.mem_cons_self,rfl,?_,?_,fun _ => rfl⟩
      · simp only [size,a]; omega
      simp only [gross,b,next,c]; omega
    obtain ⟨t,e,x,y,z,q⟩ := ih e
    refine ⟨j::t,List.mem_cons_of_mem _ e,?_,?_,?_,fun _ => rfl⟩
    · simp [x]
    · rw [size,size,y]; omega
    rw [gross,gross,z,q]; omega

theorem step_gain (m : ℕ) : stripGain (m+96) ≤ stripGain m + 12864 := by
  unfold stripGain
  simp only [← max_add_add_right]
  refine max_le_max (max_le_max (max_le_max ?_ ?_) (max_le_max ?_ ?_))
    (max_le_max ?_ ?_)
  all_goals omega

theorem extend {z : ℕ} {l : List ℕ} (h : enough z z l) (k : 569 ≤ z) :
    ∃ t, enough (z+96) (z+96) t := by
  obtain ⟨_,b,c,d,e⟩ := h
  obtain ⟨t,r,s,u,v,_⟩ := grow (e k)
  have i := step_gain (z+1)
  rw [show z+1+96=z+96+1 by omega] at i
  exact ⟨t,List.ne_nil_of_mem r,by omega,by omega,by omega,fun _ => r⟩

theorem all_sizes (z : ℕ) (h : 144 ≤ z) : ∃ l, enough z z l := by
  by_cases g : z ≤ 664
  · exact base checked h g
  obtain ⟨l,r⟩ := all_sizes (z-96) (by omega)
  simpa [Nat.sub_add_cancel (show 96 ≤ z by omega)] using extend r (by omega)
termination_by z

end Detour.Library.Dense

end HP3D.Profile.Runs.Strip
