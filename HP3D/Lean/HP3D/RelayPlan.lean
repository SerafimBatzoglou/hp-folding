module

public import HP3D.RelayRoles

/-! Splitting a repair reinstates the second gap as an ordinary single or a transverse long. All gap lengths and endpoints remain valid. -/
@[expose] public section
namespace HP3D.Lower.Patch
open Grid FccHP Finset
open scoped Classical
noncomputable section

open Slide Tier
namespace Relay

variable {a : Gaps} {r : ℕ → Role} {b : Jobs} {i : ℕ}
namespace Role
variable {s t : Role}

theorem pair_first (h : pairs s t) : first s := by unfold pairs at h; unfold first; tauto
theorem pair_second (h : pairs s t) : second t := by unfold pairs at h; unfold second; tauto
theorem prior_pair (h : first s) : ∃ j, s.prior = .two j := by
  rcases h with rfl|rfl|rfl <;> exact ⟨_,rfl⟩
theorem prior_next (h : second s) : s.prior = .off := by rcases h with rfl|rfl <;> rfl
theorem change_first (h : first s) : s ≠ .keep := by rcases h with rfl|rfl|rfl <;> decide
theorem change_second (h : second s) : s ≠ .keep := by rcases h with rfl|rfl <;> decide

end Role

namespace Matches
variable (h : Matches a r b) (p : Plan a b)
include h p

theorem pair (v : (r i).first) (l : i < a.length) : ∃ j, (r i).prior = .two j ∧
    ∃ d : i+1 < a.length, j.accepts a[i] a[i+1] ∧ b (i+2) ≠ .off := by
  obtain ⟨j,e⟩ := Role.prior_pair v
  have q := (h.typed i (Role.change_first v)).2.trans e
  rcases p.progress i l (by simp [q]) with ⟨_,x,_⟩|⟨_,x,d,t,_,g⟩
  · rw [q] at x; contradiction
  cases q.symm.trans x
  exact ⟨j,e,d,t,g⟩

theorem plan : Plan a (act r b) := by
  refine ⟨Role.live _ p.first,?_,?_⟩
  · have c : r a.length = .keep := by
      by_contra n
      exact (Nat.lt_irrefl _) (h.typed _ n).1
    rw [act,Role.edit,ite_eq_left c,p.last]
  intro i l w
  by_cases f : (r i).first
  · obtain ⟨j,e,_,u,_⟩ := h.pair p f l
    obtain ⟨m,x,y⟩ := Role.head_ok f e u
    have s := Role.pair_second (h.forward _ f)
    refine .inl ⟨m,by rw [act,Role.edit,ite_eq_right (Role.change_first f),x],y,?_⟩
    rw [act,Role.edit,ite_eq_right (Role.change_second s)]
    rcases s with s|s <;> rw [s] <;> decide
  by_cases t : (r i).second
  · obtain ⟨j,rfl,a⟩ := h.backward i t
    obtain ⟨g,d,_,u,k⟩ := h.pair p (Role.pair_first a) (by omega)
    obtain ⟨m,x,y⟩ := Role.second_ok a d u
    exact .inl ⟨m,by rw [act,Role.edit,ite_eq_right (Role.change_second t),x],y,Role.live _ k⟩
  by_cases v : r i = .keep
  · rw [act,Role.edit,ite_eq_left v] at w ⊢
    rcases p.progress i l w with ⟨m,e,y,g⟩|⟨m,e,d,y,q,g⟩
    · exact .inl ⟨m,e,y,Role.live _ g⟩
    have a : r (i+1) = .keep := by
      by_contra n
      have x := (h.typed (i+1) n).2.symm.trans q
      have b : (r (i+1)).second := by
        cases eq : r (i+1) <;> simp [eq,Role.prior,Role.second] at *
      obtain ⟨k,z,c⟩ := h.backward _ b
      rw [show k=i by omega] at c
      exact f (Role.pair_first c)
    exact .inr ⟨m,e,d,y,by rw [act,Role.edit,ite_eq_left a,q],Role.live _ g⟩
  have a : (r i).ordinary := by
    cases eq : r i <;> simp [eq,Role.first,Role.second,Role.ordinary] at *
  have d := (h.typed i v).2
  have j : ∃ m, (r i).prior = .one m := by
    rcases a with e|e|e <;> rw [e] <;> exact ⟨_,rfl⟩
  obtain ⟨m,y⟩ := j
  rcases p.progress i l (by rw [d,y]; simp) with ⟨_,e,x,g⟩|⟨_,e,_⟩
  · obtain ⟨n,u,v'⟩ := Role.normal_ok a (d.symm.trans e) x
    exact .inl ⟨_,by rw [act,Role.edit,ite_eq_right v,u],v',Role.live _ g⟩
  rw [d,y] at e; contradiction

end Matches

end Relay
end
end HP3D.Lower.Patch
