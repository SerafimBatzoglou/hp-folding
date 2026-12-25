module

public import HP3D.ZeroLoad

/-! Relate the terminal tests to actual changed stations and bound their incident charges. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

namespace Terminal
open Run

theorem crossing : ∀ᶠ z in bulk, Endcap.extension z.fits z.i.1 z.i.2 ↔
    (D z ∧ ¬F z ∧ (¬D (ahead.go z) ∨ ¬M (below.go (ahead.go z)))) ∧ access z := by
  filter_upwards [interior,next_test,below_eq,below.via lifted,ahead.via target_read,ahead_eq] with z e n d f v w
  rw [Endcap.extension,Endcap.ending,access,viaPass,viaLift,← f]
  simp only [D,n,M,v]
  simp only [Move.go,w.1,w.2,d,nextZ,donate,F,sees,active_ok e,inner_ok e,true_and,
    Bool.not_eq_true]

theorem saving_hole : ∀ᶠ z in bulk, Endcap.aperture z.s z.a z.r z.i.1 z.i.2 ↔
    S z ∧ viaFill z := by
  filter_upwards [interior,below_eq,below.via interior,target_read,double_read]
    with z v e g p d
  have a := active_ok g
  simp only [Move.go,e,nextZ] at a
  simp only [Endcap.aperture,inner_ok v,active_ok v,a,true_and,viaFill,FL,Y,p,d]
  rfl

theorem qualifying : ∀ᶠ z in bulk, qualifies z →
    D z ∧ B (below.go z) ∧ ¬Late (below.go z) ∧ ¬D (ahead.go z) ∧ (F z → canceled z) := by
  filter_upwards [short_iff,long_iff,access_info,long_partner,causes] with z s l p g c h
  rcases h with ⟨n,a⟩|⟨n,a⟩
  · obtain ⟨u,v,w⟩ := s.mp n
    exact ⟨u,(p a).1,(p a).2,fun k => g k w,fun t => (v t).elim⟩
  obtain ⟨u,_,w⟩ := l.mp n
  obtain ⟨b,d⟩ := p (.inl a)
  refine ⟨u,b,d,w,fun f => c.mpr (.inr ?_)⟩
  rcases a with a|a
  · exact .inl ⟨f,a⟩
  exact .inr (.inl ⟨f,a⟩)

theorem returned : ∀ᶠ z in bulk, restored z ↔ erased z ∧ (qualifies z ∨ lastZero z) := by
  filter_upwards [crossing,saving_hole,short_iff,long_iff,qualifying,erase_iff,
    erased_miss,causes,zero_iff,zero_head] with z a b s l q g m c t j
  rw [restored,Endcap.back,Endcap.returned,a,b]
  refine and_congr_right fun e => ?_
  have u := m e
  have v := (g.mp e).1.2
  constructor
  · rintro (⟨⟨d,f,k⟩,o⟩|⟨w,t⟩)
    · by_cases i : D (ahead.go z)
      · exact .inr (t.mpr ⟨d,i,k.resolve_left (not_not.mpr i),o⟩)
      left
      by_cases y : S z
      · exact .inl ⟨s.mpr ⟨d,f,y⟩,.inl o⟩
      exact .inr ⟨l.mpr ⟨d,y,i⟩,o⟩
    have n : ¬F z := fun y => v (c.mpr (.inr (.inr (.inr ⟨F₁_iff.mpr ⟨y,w⟩,t⟩))))
    exact .inl (.inl ⟨s.mpr ⟨u,n,w⟩,.inr t⟩)
  rintro (h|h)
  case inr => exact .inl ⟨⟨u,mt (j h) v,.inr (t.mp h).2.2.1⟩,(t.mp h).2.2.2⟩
  obtain ⟨_,_,_,d,f⟩ := q h
  have y : ¬F z := mt f v
  rcases h with ⟨n,o|t⟩|⟨_,o⟩
  · exact .inl ⟨⟨u,y,.inl d⟩,o⟩
  · exact .inr ⟨(s.mp n).2.2,t⟩
  exact .inl ⟨⟨u,y,.inl d⟩,o⟩

theorem load_bound : ∀ᶠ z in bulk, restored z → Bond.load z ≤ 4 := by
  filter_upwards [returned,qualifying,erase_iff,Bond.terminal,zero_bound,zero_head] with z e q g t v p h
  obtain ⟨a,b⟩ := e.mp h
  rcases b with b|b
  case inr => exact v b (mt (p b) (g.mp a).1.2)
  obtain ⟨_,c,d,v,f⟩ := q b
  exact t (mt f (g.mp a).1.2) v d (wall_iff.mp c).2

end Terminal
end Scene
end
end HP3D.Profile
