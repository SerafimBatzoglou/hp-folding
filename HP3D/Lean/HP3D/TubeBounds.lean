module

public import HP3D.ShortPayment

/-! Height bounds for an arbitrary wire, plus the central reflection used to exchange the two gaps of an overlapping triple. -/
@[expose] public section
namespace HP3D.Profile.Runs.Returns
open Finset Filter Topology
open scoped Classical


namespace Tube
open Grid Lower FccHP

variable {x y : Cell} {s : Set Cell} {v : Track} {n k : ℕ}

theorem start_bound (h : Trace s x y n v) (i : ℕ) (a : i ≤ n) :
    v i 1 ≤ x 1 + i := by
  induction i with
  | zero => simp [h.start]
  | succ i ih =>
    have := (h.step i a).bound 1
    specialize ih (by omega)
    omega

theorem finish_bound (h : Trace s x y n v) (i : ℕ) (a : i ≤ n) :
    v i 1 ≤ y 1 + (n-i:ℕ) := by
  have t := start_bound h.reverse (n-i) (Nat.sub_le ..)
  simpa only [Nat.sub_sub_self a] using t

theorem cap (w : Wire s x y n k) (m : ℤ) (a : x 1 + y 1 + n ≤ 2*m+1) :
    Wire (s ∩ {p | p 1 ≤ m}) x y n k := by
  obtain ⟨v,h,d,u⟩ := w
  refine ⟨v,⟨h.start,h.finish,?_,h.step⟩,d,u⟩
  intro i e
  have := start_bound h i e
  have := finish_bound h i e
  exact ⟨h.inside _ e,by change v i 1 ≤ m; omega⟩

theorem reflect_step (d : Cell) (h : Step x y) : Step (d-x) (d-y) := by
  have u : Step y x := h.symm
  simp only [Step,Adj,site_sub,sub_sub_sub_cancel_left]
  exact u

theorem reflect_steps (d : Cell) (v : Track) (n : ℕ) :
    steps (fun i => d-v i) n = (steps v n).map (fun u => -u) := by
  apply List.ext_getElem
  · simp
  intro i h e
  rw [steps_get,List.getElem_map,steps_get,site_sub,site_sub,neg_sub,sub_sub_sub_cancel_left]

theorem reflect_short {p : Path} (h : Short k p) : Short k (p.map (fun u => -u)) := by
  obtain ⟨l,a,rfl⟩ := h
  refine ⟨l.map (fun r => (r.1,-r.2)),by simpa,?_⟩
  clear a
  induction l with
  | nil => rfl
  | cons r l ih => simp [expand] at ih ⊢; exact ih

theorem reflect (w : Wire s x y n k) (d : Cell) :
    Wire {p | d-p ∈ s} (d-x) (d-y) n k := by
  obtain ⟨v,h,t,g⟩ := w
  refine ⟨fun i => d-v i,⟨by rw [h.start],by rw [h.finish],?_,?_⟩,?_,?_⟩
  · intro i e
    simpa only [Set.mem_ofPred,sub_sub_cancel] using h.inside i e
  · exact fun i hi => reflect_step d (h.step i hi)
  · intro i a j b c
    exact t i a j b (by simpa using c)
  rw [reflect_steps]
  exact reflect_short g

end Tube

end HP3D.Profile.Runs.Returns
