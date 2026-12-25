module

public import HP3D.ExchangeHost

/-! An upstream vacancy needs a head below it and a miss above. The two source types exclude one of these each. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

namespace Exchange
open Run Terminal

theorem align {s : Slide} {k i j : ℕ} (e : s.active k)
    (p : (s.frame k).port i = (s.frame (target k)).port j) :
    Swap.links s k i (target k) j := by
  obtain ⟨_,d,c,_⟩ := s.target_ok e
  refine ⟨c.symm,?_⟩
  simp only [pathAt,d,c,p,Prod.mk_add_mk,add_zero,targetZ]
  rcases face k with u|u <;> rw [u] <;> simp [axis,Lower.side]; omega

theorem source_of_hole {s : Slide} {a : Gaps} {r l k i j : ℕ}
    (h : r+s.len ≤ a.length) (e : Endcap.changes h l j) (u : color k = color l)
    (p : pathAt s k i = pathAt s l j+(0,1)) :
    k = target l ∧ (s.frame l).port j = (s.frame k).port i ∧
      s.lookup missed a r l ((s.frame l).port j) ∧ s.lookup firstD a r k ((s.frame k).port i) := by
  obtain ⟨b,d,t⟩ := e
  have v := t.1.2.1
  obtain ⟨g,_,_,_⟩ := s.target_ok v
  obtain ⟨m,_,q⟩ := s.frame_has g t.1.1.1
  obtain ⟨c,x⟩ := align (i:=j) v q.symm
  obtain ⟨rfl,rfl⟩ := Swap.inject (u.trans c) (p.trans x)
  have y := t.1.2.2.2.2.1
  rw [Release.longStart,lookup_both,Bool.and_eq_true] at y
  exact ⟨rfl,q.symm,((Release.paired_rule h b t.1.1).mp t.2).1.1,by rw [q]; exact y.1⟩

theorem clear_center : ∀ᶠ z in bulk, event z →
    ∀ i : ℕ, (z.s.frame z.i.1).port i = z.i.2 →
    ∀ l j, color z.i.1 = color l → Endcap.changes z.fits l j →
      pathAt z.s z.i.1 i ≠ pathAt z.s l j+(0,1) := by
  filter_upwards [flags,below.inverse.via below_eq,below.inverse.undo,
    below.inverse.via interior] with z t y a g m i p l j c w v
  obtain ⟨d,b,u,f⟩ := source_of_hole z.fits w c v
  rw [p] at f b
  rcases (t m).2.2.2.2 with r|r
  · exact r f
  rw [Move.inv_inv] at a
  have e : nextZ (below.inverse.go z).i = z.i := y.symm.trans (congrArg Scene.i a)
  obtain ⟨_,x,y',_⟩ := z.s.target_ok (active_ok g)
  obtain ⟨_,x',y'',_⟩ := z.s.target_ok w.2.2.1.2.1
  have h : target (below.inverse.go z).i.1 = target l := (congrArg Prod.fst e).trans d
  have k : (below.inverse.go z).i.1 = l := by
    rw [h] at x y'
    have n := y'.symm.trans y''
    apply Slide.unique n
    rw [x',targetZ,targetZ,n] at x
    omega
  apply r
  unfold D sees
  have a₂ := congrArg Prod.snd e
  change (below.inverse.go z).i.2 = z.i.2 at a₂
  rw [k,a₂,← b]
  exact u

end Exchange
end Scene
end
end HP3D.Profile
