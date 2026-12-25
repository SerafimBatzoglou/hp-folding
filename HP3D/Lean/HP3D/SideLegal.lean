module

public import HP3D.SideStock

/-! Simultaneous side changes in any valid chart. Translating the new rays back to their original positions proves uniqueness. -/
@[expose] public section
namespace HP3D.Lower.Patch
open Grid FccHP Finset
open scoped Classical
noncomputable section

open Slide Tier
namespace Flank

variable {s : Slide} {a : Gaps} {r k l i j : ℕ} {b : Chart} {f : Flags} {q : Token}

variable (v : Permits s b f)
include v

theorem lift_back (u : shifted s f k i q) :
    (b k i).has (pathAt s k i) (q.1+(0,1),Tier.base) := by
  have p := (v k i u.1).pair
  rcases u.2.2 with a|a
  · rw [a,add_assoc,show ((0,-1):Pos)+(0,1) = 0 by decide]
    refine ⟨(0,Tier.base),?_,rfl⟩
    rcases p with e|e <;> simp [e,Job.stock,Duo.uses,full]
  rw [a,add_assoc,show ((1,-1):Pos)+(0,1) = (1,0) by decide]
  refine ⟨((1,0),Tier.base),?_,rfl⟩
  rcases p with e|e <;> simp [e,Job.stock,Duo.uses,full]

theorem no_shift (hl : l ≤ s.last) (c : color k = color l) (dj : j ≤ s.size l)
    (u : shifted s f k i q) (w : carry s b f l j q) : False := by
  obtain ⟨x,y,g⟩ := (v k i u.1).column l hl c j dj q u.2 w.1
  exact w.2.2 ⟨x,k,i,u.1,c,y⟩ g

theorem no_plug (hl : l ≤ s.last) (c : color k = color l) (dj : j ≤ s.size l)
    (u : plug s b f k i q) (w : carry s b f l j q) : False := by
  obtain ⟨⟨_,m,n,t,d,e⟩,rfl⟩ := u
  rw [e,add_assoc,show ((1,-1):Pos)+(-1,1) = 0 by decide,add_zero] at w
  obtain ⟨rfl,rfl⟩ := (v m n t).bare l hl (d.trans c) j dj w.1
  exact w.2.1 t rfl

theorem legal (h : Legal s a r b) : Legal s a r (chart s b f) := by
  refine ⟨fun _ e => plans v (h.plans _ e),?_,?_⟩
  · intro k hk i d t w
    rcases classify v w with p|p|⟨⟨_,m,n,u,c,g⟩,rfl⟩
    · exact h.bounds k hk i d _ p.1
    · exact (v k i p.1).room _ p.2
    have y := v m n u
    rw [Allowed,ite_eq_left rfl,g,add_assoc,show ((1,-1):Pos)+(-1,1) = 0 by decide,add_zero,← c]
    right
    simp only [Slide.safe,Set.mem_ofPred_eq,point,pathAt,axis_twice]
    refine ⟨s.good_level y.valid,.inr ?_⟩
    have t := y.band
    simp only [px]
    unfold band at t
    omega
  intro k hk l hl c i d j g t u w
  rcases classify v u with x|x|x <;> rcases classify v w with y|y|y
  · exact h.unique k hk l hl c i d j g _ x.1 y.1
  · exact (no_shift v hk c.symm d y x).elim
  · exact (no_plug v hk c.symm d y x).elim
  · exact (no_shift v hl c g x y).elim
  · exact h.unique k hk l hl c i d j g _ (lift_back v x) (lift_back v y)
  · exact (x.2.1 (congrArg Prod.snd y.2)).elim
  · exact (no_plug v hl c g x y).elim
  · exact (y.2.1 (congrArg Prod.snd x.2)).elim
  exact Swap.inject c (add_right_cancel (Prod.mk.inj (x.2.symm.trans y.2)).1)

end Flank
end
end HP3D.Lower.Patch
