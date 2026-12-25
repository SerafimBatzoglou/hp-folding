module

public import HP3D.ExchangeClear

/-! The source and guard tests imply all the finite conditions at every actual deletion in the bulk. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

namespace Exchange
open Run Terminal

theorem neighbor_ok : ∀ᶠ z in bulk, guard z →
    ¬Release.removed z.fits z.i ∧ ¬Release.removed z.fits (before.go z).i := by
  filter_upwards [interior,before.via interior,guard_passes,before.via erase_iff,erased_miss]
    with z g u t e p b
  constructor
  · exact fun q => q.elim (fun v => v (inner_ok g).1) (fun v => (single_info b.1).2.1 (p v))
  exact fun q => q.elim (fun v => v (inner_ok u).1) (fun v => t b (e.mp v).1.1)

theorem paired_job : ∀ᶠ z in bulk, event z → erased z →
    ∀ i < z.s.size z.i.1, (z.s.frame z.i.1).port i = z.i.2 →
    (Endcap.row z.fits z.i.1).job i = .two .skip := by
  filter_upwards [interior,flags,crossing,single_no] with z u f a q p e i l b
  have v : ¬Endcap.extension z.fits z.i.1 z.i.2 := fun h => (q p.1.1).2 (a.mp h).2
  have k := Endcap.job_pair z.fits (index_ok u).1 (inner_ok u) l b e.1 v
  rw [ite_eq_right (show ¬z.s.lookup oneNext z.a z.r z.i.1 z.i.2 from (f p).2.1)] at k
  exact k

theorem ready : ∀ᶠ z in bulk, event z → erased z → Terminal.feasible z := by
  filter_upwards [interior,paired_job,flags,ahead.via no_denial,ahead_eq,next_safe,
    below_eq,below.via single_job,below.via neighbor_ok,after_below,slant_eq,clear_center]
    with z g r t q u y a b m v w d e l
  have hk := (index_ok g).1
  have h := inner_ok g
  obtain ⟨i,k,p⟩ := z.s.frame_has hk h.1
  have f := t e
  have j := r e l i k p
  have n := q f.2.2.2.1
  have c := (safe_iff.mp (y f.1)).2.1
  have x : (z.s.frame z.i.1).port (i+1:ℕ) = later z.i.1 z.i.2 := by
    rw [z.s.next_port,p]; rfl
  simp only [quietAt,F,sees,Move.go,u.1,u.2] at n c
  rw [← x] at c
  obtain ⟨r₁,r₂⟩ := Swap.follows z.fits hk j (n _ (internal hk h p) x) c
  have o := m e.1
  rw [v] at o
  simp only [Move.go,a,w] at o
  refine ⟨g,⟨i,p,hk,k,by rw [p]; exact h.1,j,?_,r₁,r₂,d e i p⟩,o.2,o.1⟩
  obtain ⟨t₁,_,_,_⟩ := z.s.target_ok (active_ok g)
  obtain ⟨n₁,n₂,n₃⟩ := z.s.frame_has t₁ h.1
  have l' := b e.1
  simp only [Move.go,a,nextZ] at l'
  exact ⟨n₁,n₂,t₁,align (active_ok g) (p.trans n₃.symm),l' _ n₂ n₃⟩

theorem earned (L : Limit) :
    7/2 + L.rate positive + Sample.neutral (zeroPrice L.rate)/2 + 2*prob L event ≤ L.Q :=
  swaps L event ready unused_event

end Exchange
end Scene
end
end HP3D.Profile
