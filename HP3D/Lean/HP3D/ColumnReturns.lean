module

public import HP3D.ColumnOffsets

/-! Uniform return guarantee for every finite row board addressing complete windows of the original sample. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace Columns

open Returns

variable {ι : Type} {t : Sample} {s : ℕ}

def Reads (t : Sample) (m : ℕ) (p : Returns.Probe ι (Fin s)) :=
  (∀ i ≤ m, ∃ u : Window t s, p.free i = u.sees pairMask) ∧
  ∃ u : Window t s, ∃ left, p.extra = u.sees (tripleMask left)

def Addressed (t : Sample) (j : Join ι (Fin s)) :=
  ∀ b, Reads t 7 (j.source.back b) ∧ Reads t 5 (j.source.front b)

variable {lo : ℕ} {δ : ℝ}

theorem avail [NeZero s] (h : GoodWindows t lo δ) (d : 2*t.span ≤ s)
    {m : ℕ} {p : Returns.Probe ι (Fin s)} (a : Reads t m p) : Available lo m δ p.rates := by
  constructor
  · intro i e
    obtain ⟨u,k⟩ := a.1 i e
    change (lo:ℝ)/1000 ≤ frequency (p.free i) + δ
    rw [k]
    exact (h s d u).1
  obtain ⟨u,left,k⟩ := a.2
  change _ ≤ frequency p.extra + δ
  rw [k]
  exact (h s d u).2 left

def BoardBound (t : Sample) (v w : ℕ) (δ : ℝ) :=
  ∀ {ι α : Type} [DecidableEq ι] [Fintype ι] {s : ℕ} [NeZero s], 2*t.span ≤ s →
  ∀ (I : Finset α) (J : α → Join ι (Fin s)), (∀ j ∈ I, Addressed t (J j)) →
  ∀ other : (ι → Fin s) → ℝ, ∃ x : ι → Fin s, expect other +
        ((v:ℝ)*(∑ j ∈ I, ((J j).k : ℝ)) + w*(∑ j ∈ I, ((J j).hh.toNat : ℝ)))/1000000 ≤
      other x + (∑ j ∈ I, (J j).cash x) + 56*δ*(∑ j ∈ I, ((J j).k : ℝ))

theorem boards {L : Limit} {hi v w : ℕ} (a : Covers L lo hi) (m : (lo,v,w) ∈ menu)
    (e : 0 < δ) : ∀ᶠ t in L.net, BoardBound t v w δ := by
  filter_upwards [all_good a (within m) e] with t h
  intro ι α _ _ s _ big I J d other
  apply simultaneous I J m e.le _ other
  intro j g b
  exact ⟨avail h big (d j g b).1,avail h big (d j g b).2⟩

end Columns

end
end HP3D.Profile.Runs
