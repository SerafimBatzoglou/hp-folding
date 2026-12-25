module

public import HP3D.CompactCubicGoal
public import HP3D.RefinedGoal

/-! One numerical obstruction after the match cutoff, keeping the replacement price on every profile. -/
@[expose] public section
namespace HP3D.Profile
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

namespace Compact
open Local.Batch.Quotient (observe)
open Runs.Strip.Detour.Library (selected)

structure DomainLeft (z : Stats) : Prop where
  counts : Range z
  miss : ∀ i ∈ selected, z.offer i < z.target
  mix : z.mix < z.target
  matched : z.v < 7/50
  longs : z.x+z.v < 271/1000
  base : 76/1000000 + 777/1000*(z.x+z.v) < z.base
  loss : z.base < 9*z.x*(z.G+z.v)
  floor : 157417/1000000 + 1493/10000*(z.x+z.v) < z.G
  ceiling : z.G+46/100*z.v < 612/1000
  high : 0 < z.high
  split : (z.offer 32 < z.target ∧ 0 < z.low) ∨
    (z.target ≤ z.offer 32 ∧ z.Region)

theorem domain {z : Stats} (r : Range z) (miss : ∀ i ∈ selected, z.offer i < z.target)
    (mix : z.mix < z.target) (matched : z.v < 7/50) (cost : z.base < 9*z.x*(z.G+z.v))
    (f : z.F ≤ z.Y) (g : z.F ≤ z.R - z.Y) (y : 0 ≤ z.Y) (d : 0 ≤ z.D) :
    DomainLeft z := by
  have a := miss 2 (by decide +kernel)
  have b := miss 4 (by decide +kernel)
  have c := miss 8 (by decide +kernel)
  have l := add_nonneg r.nonneg r.matched
  have G : z.G ∈ Set.Icc (0:ℝ) 1 := ⟨l.trans r.longs, by linarith only [r.used,r.matched]⟩
  have R : z.R ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by linarith only [r.matched,r.supply],by linarith only [G.1,r.starts]⟩
  have hi := z.above (miss 33 (by decide +kernel)) (miss 36 (by decide +kernel))
    (miss 37 (by decide +kernel))
  refine ⟨r,miss,mix,matched,r.long_cap a,z.margin G.2 l mix,cost,?_,?_,hi,?_⟩
  · simp only [Stats.mix,Stats.returnPrice,Stats.target,Stats.U,Stats.offer] at b mix
    linarith only [b,mix,f,g,l]
  · unfold Stats.high at hi
    linarith only [hi,r.matched,y,d]
  rcases lt_or_ge (z.offer 32) z.target with h|h
  · exact .inl ⟨h,z.below f g b c h⟩
  exact .inr ⟨h,z.region G R r.nonneg r.matched a h mix cost⟩

def Residual := ∀ p : ArcId → ℝ, Flow p → DomainLeft (observe (col p)) →
  (observe (col p)).target ≤ score (col p)

theorem finish_residual (physical : Layouts selected) (extra : Extra)
    (cert : Residual) : ThreeQuarters := by
  apply after_upper
  apply finish
  intro L
  obtain ⟨flow,eq,bound⟩ := realization L
  have a := flow.range
  have b := cert _ flow
  have c := Cubic.cutoff flow
  change _ → _ → 7/50 ≤ (observe (col (witness L))).v → _ at c
  have e : score (col (witness L)) < L.stats.target := bound.trans_lt L.shortfall
  rw [eq] at a b c
  have miss : ∀ i ∈ selected, L.stats.offer i < L.stats.target :=
    fun i hi => L.gap (physical L i hi)
  apply (not_lt_of_ge (b _)) e
  apply domain a miss ((extra L).trans_lt L.shortfall)
  · exact lt_of_not_ge fun v => (not_lt_of_ge (c (miss 1 (by decide +kernel))
      (miss 2 (by decide +kernel)) v)) e
  · have u : 7+2*L.stats.G ≤ 2*L.Q + 18*L.stats.x*(L.stats.G+L.stats.v) := L.transverse
    unfold Stats.base
    linarith only [u,L.shortfall]
  · simp only [Limit.stats]
    exact History.first L
  · simp only [Limit.stats]
    exact History.second L
  · simp only [Limit.stats]
    exact History.nonneg L _
  rw [L.D_eq]
  exact History.nonneg L _

end Compact

namespace Runs.Strip.Detour.Library

theorem after_cutoff (s : Verified (Train.bill .steep)) (p : Verified Dense.basic)
    (w : ∀ i ∈ pending, Affine.Paid i) (r : Compact.Residual) : ThreeQuarters := by
  obtain ⟨_,_,_,_,_,u,d,h⟩ := s
  obtain ⟨_,_,_,_,_,v,e,k⟩ := p
  have all : ∀ i ∈ Affine.ids, Affine.Paid i := by
    apply remaining
    intro i hi
    rw [show seven=insert 35 pending by decide +kernel] at hi
    rcases mem_insert.mp hi with rfl|hi
    · exact Refined.paid
    exact w i hi
  obtain ⟨a,b⟩ := assembled (u.steep d h) (v.plain e k) all
  exact Compact.finish_residual a b r

end Runs.Strip.Detour.Library
end
end HP3D.Profile
