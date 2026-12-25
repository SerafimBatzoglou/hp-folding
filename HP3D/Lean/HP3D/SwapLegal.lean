module

public import HP3D.SwapStock

/-! Simultaneous exchanges are legal for any subset passing the local checks. -/
@[expose] public section
namespace HP3D.Lower.Patch
open Grid FccHP Finset
open scoped Classical
noncomputable section

open Slide Mode Tier
namespace Swap
variable {s : Slide} {a : Gaps} {r k l i j : ℕ} {x u : ℤ} {t : Tier} {q : Token}

variable {h : r+s.len ≤ a.length} {f : Flags} (v : Permits h f)

include v

theorem safe (hk : k ≤ s.last) (d : i ≤ s.size k)
    (w : (chart h f k i).has (pathAt s k i) q) : Allowed s k q := by
  rcases classify v hk d w with m|⟨e,p,g⟩|⟨⟨l,j,b,u,p⟩,rfl⟩
  · exact bounds h hk d m.1
  · obtain ⟨_,_,z,⟨c,y⟩,_⟩ := (v k i e).single
    rw [Allowed,ite_eq_right g,p,y,c,level_at,axis_twice]
    exact s.good_level z
  rw [Allowed,ite_eq_left rfl,← p,add_assoc,show ((0,1):Pos)+(0,-1) = 0 by decide,
    add_zero,← u]
  have n := v l j b
  right
  simp only [Slide.safe,Set.mem_ofPred_eq,point,pathAt,axis_twice]
  refine ⟨s.good_level n.valid,.inr ?_⟩
  have t := n.band
  simp only [px]
  unfold band at t
  omega

theorem legal : Legal s a r (chart h f) := by
  refine ⟨fun _ k => plans v k,fun _ k _ d _ t => safe v k d t,?_⟩
  intro k hk l hl e i d j g t u w
  rcases classify v hk d u with a|a|a <;> rcases classify v hl g w with b|b|b
  · exact unique h hk hl e d g a.1 b.1
  · exact (no_intake v hk e.symm d b a).elim
  · exact (no_plug v e.symm b a).elim
  · exact (no_intake v hl e g a b).elim
  · exact inject e (add_right_cancel (a.2.1.symm.trans b.2.1))
  · exact (a.2.2 (congrArg Prod.snd b.2)).elim
  · exact (no_plug v e a b).elim
  · exact (b.2.2 (congrArg Prod.snd a.2)).elim
  exact inject e (add_right_cancel (Prod.mk.inj (a.2.symm.trans b.2)).1)

theorem preserves (k i : ℕ) :
    Job.report (color k) (pathAt s k i) (Endcap.chart h k i) ⊆
      Job.report (color k) (pathAt s k i) (chart h f k i) := by
  by_cases p : f k i
  · rw [chart,ite_eq_left p,send v p,Job.report,Job.report,Duo.more,union_empty]
    exact subset_union_left
  rw [chart,ite_eq_right p]
  split
  next e => rw [take v e]; exact Subset.refl _
  exact Subset.refl _

theorem earns : ∃ B, credit (Profile.segment a r s.len) B ≤
    10*gain 6 (Profile.segment a r s.len) + 176280 ∧ Release.pays s (Endcap.chart h) B ∧
      Release.pays s (chart h f) B := by
  obtain ⟨B,t,b⟩ := (legal v).earns h
  exact ⟨B,t,fun k hk i d => (preserves v k i).trans (b k hk i d),b⟩

end Swap
end
end HP3D.Lower.Patch
