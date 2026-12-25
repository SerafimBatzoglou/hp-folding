module

public import HP3D.SwapEdges

/-! Link the new exterior H sites and their two retained neighbors to the approved exchanges. -/
@[expose] public section
namespace HP3D.Lower.Patch
open Grid FccHP Finset
open scoped Classical
noncomputable section

open Slide Mode Tier
namespace Swap
variable {s : Slide} {a : Gaps} {r k l i j : ℕ} {x : ℤ} {t : Tier} {q : Token}

variable (h : r+s.len ≤ a.length)
structure Ready (z : Ix) : Prop where
  inner : s.interior z
  pair : ∃ i : ℕ, (s.frame z.1).port i = z.2 ∧ Can h z.1 i
  prev : ¬Release.removed h (Fund.diag z)
  aligned : ¬Release.removed h (nextZ z)

def jobs (s : Slide) (I : Finset Ix) : Flags := fun k i =>
  ∃ x : ℕ, (k,x) ∈ I ∧ (s.frame k).port i = x

variable {h} {I : Finset Ix} (u : ∀ z ∈ I, Ready h z) {B : Finset Site}

theorem locate {z : Ix} (e : s.interior z)
    (v : (s.frame z.1).port i = z.2) :
    site (knob (color z.1) (pathAt s z.1 i+(0,1))) = tipAt z := by
  obtain ⟨_,d,c,_⟩ := s.target_ok (active_ok e)
  have b := (before_inner e).1.1
  have w : 0 ≤ earlier z.1 z.2 := by omega
  simp only [knob,pathAt,Prod.mk_add_mk,v,add_zero,axis_twice,axis_plus (face z.1),
    tipAt,moved,Fund.diag,displaced,later,c,d,targetZ,Int.toNat_of_nonneg w]
  simp [earlier]

theorem saw (b : Release.pays s (Endcap.chart h) B) (z : Ix)
    (k : z.1 ≤ s.last) (p : ¬Release.removed h z) : old z ∈ B :=
  Endcap.present h b k (not_not.mp fun t => p (.inl t)) (fun t => (p (.inr t)).elim)

include u
theorem permitted : Permits h (jobs s I) := by
  rintro k i ⟨x,m,v⟩
  obtain ⟨j,p,d⟩ := (u _ m).pair
  have := same_port (v.trans p.symm)
  rwa [show i=j by omega]

theorem tips (b : Release.pays s (chart h (jobs s I)) B) : I.image tipAt ⊆ B := by
  intro y g
  obtain ⟨z,m,rfl⟩ := mem_image.mp g
  obtain ⟨i,p,d⟩ := (u z m).pair
  have t : jobs s I z.1 i := ⟨z.2,m,p⟩
  apply b z.1 d.valid i d.index.le
  rw [chart,ite_eq_left t,Job.report]
  apply mem_union_right
  unfold kind
  split <;> simp [Duo.more,locate (u z m).inner p]

theorem neighbors (b : Release.pays s (Endcap.chart h) B) (z : Ix) (e : z ∈ I) :
    old (Fund.diag z) ∈ B ∧ old (nextZ z) ∈ B := by
  have g := u z e
  have k := (s.target_ok (active_ok g.inner)).1
  exact ⟨saw b _ k g.prev,saw b _ k g.aligned⟩

theorem distinct {i' : Ix} (e : i' ∈ Endcap.moving h (Endcap.back h)) :
    moved i' ∉ I.image tipAt := by
  intro p
  obtain ⟨z,m,b⟩ := mem_image.mp p
  have q := (mem_filter.mp (mem_filter.mp e).1).2
  exact (u z m).prev (.inr (by rw [show Fund.diag z = i' from moved_inj b]; exact q.2.1))

end Swap
end
end HP3D.Lower.Patch
