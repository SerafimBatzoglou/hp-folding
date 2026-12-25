module

public import HP3D.RelayAddress

/-! An erased endpoint outside terminal returns retains its pair unless explicitly sent to an exchange. The partner job remains off. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

namespace Assembly
open Relay Trade Run EvenRun Transfer Extension

def Suitable (q : Event) := ∀ z, q z → Trade.tapped z
theorem Suitable.feasible {q : Event} (v : Suitable q) :
    ∀ z, q z → Terminal.feasible z := fun z d => (v z d).2.2

def acts (q : Event) (z : Scene) (j : Job) := ∀ i, At z i → jobs q z z.i.1 i = j

variable {q : Event} {z : Scene} {i : ℕ} (v : Suitable q)

theorem sends (h : At z i) (t : swaps q z.fits z.i.1 i) : q z := by
  obtain ⟨x,b,d⟩ := t
  obtain rfl : x = z.i.2 := Nat.cast_injective (R:=ℤ) (d.symm.trans h.2)
  exact (mem_filter.mp b).2

include v in
theorem stays {j : Job} (u : j ≠ .two .skip) (f : j ≠ .one .one)
    (e : (Endcap.row z.fits z.i.1).job i = j) (m : j ≠ .two .save) :
    jobs q z z.i.1 i = j := by
  have k := permits v.feasible z.fits
  have n : ¬swaps q z.fits z.i.1 i := fun t => u (e.symm.trans (k _ _ t).pair)
  have l : ¬Swap.accept z.s (swaps q z.fits) z.i.1 i :=
    fun t => f (e.symm.trans (Swap.host k t).2.2)
  rw [jobs,Swap.chart,ite_eq_right n,ite_eq_right l]
  exact Swap.unchanged z.fits m e

def intact (q : Event) (z : Scene) := erased z ∧ ¬Terminal.payable z ∧ ¬q z

include v in
theorem pair : ∀ᶠ z in bulk, intact q z →
    acts q z (.two (if S z then .save else .skip)) ∧ acts q (next z) .off := by
  filter_upwards [interior,Terminal.returned,right_step,here,ahead_eq]
    with z g r a u t h
  have b : ¬Terminal.restored z := fun d => h.2.1 (r.mp d).2
  have l : ¬Endcap.extension z.fits z.i.1 z.i.2 := fun e => b ⟨h.1,.inl e⟩
  have d : ¬Endcap.aperture z.s z.a z.r z.i.1 z.i.2 := fun e => b ⟨h.1,.inr e⟩
  have hk := (index_ok g).1
  have m (i : ℕ) (y : At z i) := Endcap.job_pair z.fits hk (inner_ok g) y.1 y.2 h.1.1 l
  constructor
  · intro i y
    have n : ¬swaps q z.fits z.i.1 i := fun f => h.2.2 (sends y f)
    have k : ¬Swap.accept z.s (swaps q z.fits) z.i.1 i := by
      intro w
      have := (m i y).symm.trans (Swap.host (permits v.feasible z.fits) w).2.2
      contradiction
    have f : ¬Endcap.changes z.fits z.i.1 i := by
      intro w
      have e := w.2.2.1
      rw [y.2] at e
      exact d e
    rw [jobs,Swap.chart,ite_eq_right n,ite_eq_right k,
      Endcap.chart,Board.updated,alter,ite_eq_right f]
    refine (m i y).trans ?_
    by_cases x : S z <;> simp only [S,sees] at x ⊢ <;> simp [x]
  obtain ⟨i,y⟩ := u
  intro j w
  obtain rfl := w.unique (a i y)
  have b' := (Endcap.used z.fits hk i).mpr
    ⟨(Release.paired_at z.fits y.1 y.2).mp h.1.1,by rwa [y.2]⟩
  apply stays v (by decide) (by decide) _ (by decide)
  simp only [next,Move.go,t.1,Line.job,b',ite_true]

end Assembly
end Scene
end
end HP3D.Profile
