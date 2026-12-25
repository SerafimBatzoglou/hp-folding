module

public import HP3D.RelayCredit

/-! Certify the new reward for a legal reassignment after any approved family of swaps. -/
@[expose] public section
namespace HP3D.Lower.Patch
open Grid FccHP Finset
open scoped Classical
noncomputable section

open Slide Tier
namespace Relay

variable {s : Slide} {a : Gaps} {n : ℕ} {r : Schedule} {I : Finset Ix}

theorem earns (h : n+s.len ≤ a.length)
    (u : ∀ z ∈ I, Swap.Ready h z)
    (v : Valid s a n r (Swap.chart h (Swap.jobs s I)))
    (d : ∀ z ∈ s.grid, restored s r z → Release.removed h z) :
    Swap.Reward h (joint h (restored s r)) (4*I.card) := by
  obtain ⟨B,c,b⟩ := v.legal.earns h
  have t := previous_reports v b
  have g : Keeps h (restored s r) I B := by
    refine ⟨u,?_,t,?_,d⟩
    · intro k hk i j
      exact (Swap.preserves (Swap.permitted u) k i).trans (t k hk i j)
    exact fun _ m e => restored_at h v b (grid_mem.mp m).1 e
  exact g.reward c

def reserve (r : Schedule) (s : Slide) (k i : ℕ) (q : Token) :=
  ∃ u ∈ (r k i).extension, offset (pathAt s k i) u = q

structure Space (s : Slide) (r : Schedule) (b : Chart) : Prop where
  bounds : ∀ k ≤ s.last, ∀ i ≤ s.size k, ∀ t, reserve r s k i t → Allowed s k t
  vacant : ∀ k ≤ s.last, ∀ l ≤ s.last, color k = color l →
    ∀ i ≤ s.size k, ∀ j ≤ s.size l, ∀ t, reserve r s k i t →
      ¬(b l j).has (pathAt s l j) t
  unique : ∀ k ≤ s.last, ∀ l ≤ s.last, color k = color l →
    ∀ i ≤ s.size k, ∀ j ≤ s.size l, ∀ t,
      reserve r s k i t → reserve r s l j t → k = l ∧ i = j

theorem supplied {b : Chart} (v : Legal s a n b) (d : Space s r b) :
    Supplied s r b := by
  have cases' (k i : ℕ) (t : Token) (w : owns s r b k i t) :
      (b k i).has (pathAt s k i) t ∨ reserve r s k i t := by
    obtain ⟨u,g,e⟩ := w
    rcases List.mem_append.mp g with y|y
    · exact .inl ⟨u,y,e⟩
    exact .inr ⟨u,y,e⟩
  constructor
  · intro k hk i x t u
    exact (cases' k i t u).elim (v.bounds k hk i x t) (d.bounds k hk i x t)
  intro k hk l hl c i x j y t p q
  rcases cases' k i t p with e|e <;> rcases cases' l j t q with g|g
  · exact v.unique k hk l hl c i x j y t e g
  · exact (d.vacant l hl k hk c.symm j y i x t g e).elim
  · exact (d.vacant k hk l hl c i x j y t e g).elim
  exact d.unique k hk l hl c i x j y t e g

end Relay
end
end HP3D.Lower.Patch
