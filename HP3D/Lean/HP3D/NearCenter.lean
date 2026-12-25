module

public import HP3D.NearSites

/-! The old central site belongs at most to the selected pair. No vacancy or relay from a different row can occupy it. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

namespace Side
open Way Bond Revision Extension

open Assembly Relay Trade EvenRun Tier

def candidateAt (q : Event) (z : Scene) := intact q z ∧ ¬Bypass.changed z ∧ slots z

theorem no_vacancy : ∀ᶠ z in bulk, ¬M (above z) → ∀ i, At z i →
    ∀ l j, color z.i.1 = color l → Endcap.changes z.fits l j →
      pathAt z.s z.i.1 i ≠ pathAt z.s l j+(0,1) := by
  filter_upwards [below.inverse.via here,up_addr] with z a b h i y l j c e d
  obtain ⟨m,t⟩ := a
  have u : pathAt z.s (above z).i.1 m+(0,1) = pathAt z.s z.i.1 i := by
    change pathAt (below.inverse.go z).s (below.inverse.go z).i.1 m+(0,1) = _
    rw [t.place,y.place]
    change addr (above z)+(0,1) = _
    rw [b.2,add_assoc,show ((0,-1):Pos)+(0,1) = 0 by decide,add_zero]
  obtain ⟨rfl,rfl⟩ := Swap.inject (b.1.trans c) (add_right_cancel (u.trans d))
  have x := (Exchange.source_of_hole z.fits e c d).2.2.1
  apply h
  apply Run.reserve
  rw [show (z.s.frame (above z).i.1).port m = (above z).i.2 from t.2] at x
  exact x

variable {q : Event} (v : Suitable q)
include v
theorem center_old : ∀ᶠ z in bulk, candidateAt q z → ∀ i, At z i →
    ∀ l ≤ z.s.last, color z.i.1 = color l → ∀ j ≤ z.s.size l,
    (jobs q z l j).has (pathAt z.s l j) (pathAt z.s z.i.1 i,center) →
      z.i.1 = l ∧ i = j := by
  filter_upwards [no_vacancy,interior,Terminal.returned,Assembly.pair v]
    with z t g r a h i y m u c n b f
  have hk := (index_ok g).1
  by_cases s : S z
  · apply (scheduled q z v).old.unique _ hk _ u c i y.1.le n b _ _ f
    rw [(a h.1).1 i y,ite_eq_left s]
    exact ⟨(0,center),by decide,by simp [Patch.offset]⟩
  have x : ¬Endcap.extension z.fits z.i.1 z.i.2 :=
    fun e => h.1.2.1 (r.mp ⟨h.1.1,.inl e⟩).2
  have p := Endcap.job_pair z.fits hk (inner_ok g) y.1 y.2 h.1.1.1 x
  have d : (Endcap.row z.fits z.i.1).job i = .two .skip := p.trans (by
    rw [ite_eq_right (show ¬z.s.lookup oneNext z.a z.r z.i.1 z.i.2 from s)])
  exfalso
  rcases Swap.classify (permits v.feasible z.fits) u b f with w|w|⟨⟨l,j,o,k,e⟩,p⟩
  · obtain ⟨y',b'⟩ := Swap.clear z.fits c d w.1
    exact t h.2.2.1 i y m n c y' b'
  · exact w.2.2 rfl
  have a' := (Prod.mk.inj p).1
  rw [← e,add_assoc,show ((0,1):Pos)+(0,-1) = 0 by decide,add_zero] at a'
  obtain ⟨rfl,rfl⟩ := Swap.inject (c.trans k.symm) a'
  exact h.1.2.2 (sends y o)

theorem bare : ∀ᶠ z in bulk, candidateAt q z → ∀ i, At z i →
    ∀ l ≤ z.s.last, color z.i.1 = color l → ∀ j ≤ z.s.size l,
    (layout q z l j).has (pathAt z.s l j) (pathAt z.s z.i.1 i,center) →
      z.i.1 = l ∧ i = j := by
  filter_upwards [center_old v,Assembly.pair v] with z t a h i y l d c j b f
  have u := scheduled q z v
  obtain ⟨k,e,m,g,w,x,r,p,o⟩ := Relay.origin u.typed u.links d b f
  have z' : z.i.1 = k ∧ i = m := by
    rcases List.mem_append.mp r with s|s
    · exact t h i y k e (c.trans w) m g ⟨x,s,p⟩
    have r' : Relay.reserve (roles q z) z.s k m (pathAt z.s z.i.1 i,center) := ⟨x,s,p⟩
    exact Swap.inject (c.trans w) (by simpa [issuer] using ((authority q z).extra r').2)
  obtain ⟨rfl,rfl⟩ := z'
  rw [pair_kept q z y h.2.1 ((a h.1).1 i y),show Role.keep.move x = 0 from rfl,add_zero] at o
  exact Swap.inject c o


end Side
end Scene
end
end HP3D.Profile
