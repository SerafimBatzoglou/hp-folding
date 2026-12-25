module

public import HP3D.StripReduction

/-! Record both entrances of a detour. If a restored H is the first or last interior bead, append at that bead so that it can be paid as an H. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


structure Span (s : Set Cell) (x y a b : Cell) (n k : ℕ) : Prop where
  enter : Step x a
  leave : Step b y
  apart : x ≠ y
  start : x ∈ s
  finish : y ∈ s
  middle : Wire {v | v ∈ s ∧ v≠x ∧ v≠y} a b n k

namespace Span
variable {s t : Set Cell} {x y a b : Cell} {n k l : ℕ}

theorem single (i : Step x a) (j : Step a y) (d : x ≠ y)
    (h : x ∈ s) (g : y ∈ s) (e : a ∈ s) : Span s x y a a 0 k := by
  refine ⟨i,j,d,h,g,_,Trace.zero ⟨e,(step_ne i).symm,step_ne j⟩,?_,(steps_any _ _).mono ?_⟩
  · intro u hu v hv _; omega
  omega

theorem mono (p : Span s x y a b n k) (u : s ⊆ t) (e : k ≤ l) :
    Span t x y a b n l :=
  ⟨p.enter,p.leave,p.apart,u p.start,u p.finish,
    p.middle.mono (fun _ h => ⟨u h.1,h.2⟩) e⟩

theorem flip (p : Span s x y a b n k) : Span s y x b a n k :=
  ⟨p.leave.symm,p.enter.symm,p.apart.symm,p.finish,p.start,
    (Returns.Face.flip p.middle).mono (fun _ h => ⟨h.1,h.2.2,h.2.1⟩) le_rfl⟩

theorem wire (p : Span s x y a b n k) : Wire s x y (n+2) (k+2) := by
  have w := enter_exit p.middle p.enter p.leave p.apart (by simp) (by simp)
  apply w.mono _ le_rfl
  rintro v (rfl|rfl|h)
  · exact p.start
  · exact p.finish
  exact h.1

theorem first (p : Span s x y a b n k) :
    Lower.Placed [0,n] s x y (k+2) {site a} := by
  have h := Returns.Face.flip
    (Returns.Face.tack (Returns.Face.flip p.middle) p.leave.symm (by simp))
  rw [show 1+n=Lower.span [n] by simp [Lower.span,body,add_comm]] at h
  have g := Wire.edge p.enter (step_ne p.enter)
  rw [show 1=Lower.span [0] from rfl] at g
  have c := (endpoints [0] g).append (endpoints [n] h) (by
    rintro v (rfl|rfl) m
    · simp [p.apart] at m
    rfl)
  have e : Lower.span [0]=1 := rfl
  apply c.mono _ (by omega) (singleton_subset_iff.mpr (by simp))
  rintro v ((rfl|rfl)|rfl|e)
  · exact p.start
  · exact (footprint (endpoints [n] h)).1.elim (fun e => e.symm ▸ p.finish) (fun e => e.1)
  · exact p.finish
  exact e.1

theorem last (p : Span s x y a b n k) :
    Lower.Placed [n,0] s x y (k+2) {site b} := p.flip.first.reverse

end Span

end HP3D.Profile.Runs.Strip
