module

public import HP3D.CascadeVerified

/-! A long exchange which was eligible but suppressed leaves the central site and its recorded transverse spare available. -/
@[expose] public section
namespace HP3D.Lower.Patch
open Grid FccHP Finset
open scoped Classical
noncomputable section

open Slide Tier
namespace Relay

variable {s : Slide} {a : Gaps} {r k i : ℕ} {h : r+s.len ≤ a.length}
  {f : Flags} {t : Tier} (v : Swap.Permits h f) (d : Swap.Can h k i) (e : ¬ f k i)

include v d e
theorem central_free : Available s (Swap.chart h f) k (pathAt s k i,center) := by
  constructor
  · rw [Allowed,ite_eq_left rfl]
    right
    simp only [Slide.safe,Set.mem_ofPred_eq,point,pathAt,axis_twice]
    refine ⟨s.good_level d.valid,.inr ?_⟩
    have t := d.band
    simp only [px]
    unfold band at t
    omega
  intro m y c n b g
  rcases Swap.classify v y b g with w|w|⟨⟨l,j,u,x,z⟩,p⟩
  · obtain ⟨a,b⟩ := Swap.clear h c d.pair w.1
    exact d.empty m n c a b
  · exact w.2.2 rfl
  have a := (Prod.mk.inj p).1
  rw [← z,add_assoc,show ((0,1):Pos)+(0,-1) = 0 by decide,add_zero] at a
  obtain ⟨rfl,rfl⟩ := Swap.inject (c.trans x.symm) a
  exact e u

theorem spare_free (p : Swap.remote h k i) (n : t ≠ center) :
    Available s (Swap.chart h f) k (pathAt s k i+(1,1),t) := by
  have a := d.spare t n
  rw [Swap.extra,ite_eq_left p] at a
  refine ⟨Swap.bounds h d.valid d.index.le a,?_⟩
  intro l y c j b g
  rcases Swap.classify v y b g with w|⟨u,x,_⟩|⟨_,x⟩
  · obtain ⟨rfl,rfl⟩ := Swap.unique h d.valid y c d.index.le b a w.1
    have z : ¬Swap.accept s f k i := fun g => by
      have := d.pair.symm.trans (Swap.host v g).2.2
      contradiction
    rw [Swap.chart,ite_eq_right e,ite_eq_right z,Swap.unchanged h (by decide) d.pair] at g
    obtain ⟨u,m,r⟩ := g
    simp [Job.stock,Duo.uses,full] at m
    rcases m with rfl|rfl|rfl|rfl|rfl <;> simp [Patch.offset] at r
  · have z : pathAt s k (i+1) + (0,1) = pathAt s l j + (0,1) := by
      rw [path_linear s k i,add_assoc]; exact x
    obtain ⟨rfl,rfl⟩ := Swap.inject c (add_right_cancel z)
    have r := (v _ _ u).pair
    rw [Line.job,ite_eq_left (Line.pair_iff.mpr (.inl d.pair))] at r
    contradiction
  exact n (congrArg Prod.snd x)

end Relay
end
end HP3D.Lower.Patch
