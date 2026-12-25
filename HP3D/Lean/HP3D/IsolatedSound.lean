module

public import HP3D.IsolatedMasks

/-! A successful pair has a unique kind and probe. The guard on the previous column is required only at a run head. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

namespace Isolated
open Run Terminal Trade

theorem key_eq : ∀ᶠ z in bulk, ∀ c, branch c z → c = key z := by
  filter_upwards [src,below.via dst] with z s t c e
  obtain ⟨_,_,a,b⟩ := (s _).mp e.1
  have v := ((t _).mp e.2.1).2.2.2.2.2
  rw [a] at v
  exact Prod.ext a (Prod.ext b v)

theorem back : ∀ᶠ z in bulk, Trade.prev (low z) = low (Trade.prev z) ∧
    Trade.prev (Trade.prev (low z)) = low (Trade.prev (Trade.prev z)) ∧
    next (low z) = low (next z) := by
  filter_upwards [Run.backward,before.via Run.backward,Run.forward] with z b a f
  unfold low Trade.prev next
  exact ⟨b.symm,by rw [← b,← a],f.symm⟩

theorem sound : ∀ᶠ z in bulk, ∀ c ∈ codes, branch c z → pattern z := by
  filter_upwards [src,below.via dst,back,below.via first_iff] with z s t v h c u e
  obtain ⟨d,g,a,b⟩ := (s _).mp e.1
  have k := (t _).mp e.2.1
  have q := e.2.2
  unfold check at q
  rw [v.1] at q
  rw [v.2.1,v.1,v.2.2] at k
  obtain ⟨m,p,x,y,w,j⟩ := k
  have f : F (low z) → ¬F (low (Trade.prev z)) := by
    intro l r
    have r' := (F_info r).1
    rw [← v.1] at r'
    exact (h.mp l).2 r'
  refine ⟨d,g,⟨m,fun l => y (a.trans (decide_eq_true l)),?_⟩,
    ⟨p,?_,fun l => x (b.trans (decide_eq_true l))⟩,?_⟩
  · intro l
    have z' := a.trans (decide_eq_false l)
    rcases w z' with t|t
    · exact .inl t
    have n : ¬F (low z) := fun r => f r t
    exact .inr ⟨t,q.1 (by rw [j]; simp [choose,z',n,t])⟩
  · intro l
    have t := q.2 (by rw [j]; simp [choose,l])
    rw [watch,signal_and,signal_not] at t
    exact t
  rintro ⟨l,r,i,o⟩
  have z' := a.trans (decide_eq_false l)
  have w' := b.trans (decide_eq_false r)
  have n := (safe_iff.mp o).2.1
  have k' := (safe_iff.mp i).2.1
  have t : c.2.2 = 0 := by rw [j]; simp [choose,n,k']
  have m' := (mem_filter.mp u).2.1
  simp [z',w',t] at m'

theorem all_codes (L : Limit) : (∑ c ∈ codes, prob L (branch c)) ≤ prob L pattern := by
  apply enough_rate L codes branch key
  filter_upwards [key_eq,sound] with z j d c m p
  exact ⟨j c p,d c m p⟩

end Isolated
end Scene
end
end HP3D.Profile
