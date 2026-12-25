module

public import CubicHP.CoupledBranch

/-! Short exits for the tipped rule, including the first-bend variant.
A spare level also removes the single-primary exception at exit three. -/
@[expose] public section
namespace CubicHP.Ratio.Single
open LocalPlan Weave

variable {H : ℕ → Prop} {d n i k : ℕ} {u v : ℕ → ℕ}

namespace Batch

theorem shortExit (p : Batch H d n (n+2) u v)
    (e : v (n+2)+1 = d ∨ (v (n+2)+3 = d ∧ 0 < n)) :
    Template false false false d H (2*n+2) (raisedPath d n (n+1) u v) := by
  have s := p.raised (show n ≤ n+1 by omega) (by omega)
  have q := p.full (show n < n+1 by omega) (by omega)
  have g := p.spacing (show n+1 < n+2 by omega) le_rfl
  have h := p.late (n+2) le_rfl
  have := p.even
  have := (p.late (n+1) (by omega)).2.1
  rcases e with e|⟨e,l⟩
  · exact s.corner (by omega) (by omega) q p.start
      ((show v (n+2) = d-1 by omega) ▸ h.2.2)
  have a := p.order (show n ≤ n+1 by omega) (by omega)
  exact s.thirdLast (by omega) (by omega) q
    (a.separated l (Nat.zero_le _)).le (a.early l) (p.marks.rest 1 (by decide) l)
    ((show v (n+2) = d-3 by omega) ▸ h.2.2)

end Batch

/-- Ignore the first paired link completely. Neither an H on the
first anchor nor an H on the following bend is needed here. -/
theorem Ordered.skipFirst (w : Ordered n u v) (p : ∀ i, 0 < i → i ≤ n → H (u i))
    (q : ∀ i ≤ n, H (v i)) (t : u n+1 < v n) :
    Wins (pair n u v) (v 0) H (2*n) := by
  let f := fun i => edge u v (i+1)
  refine ⟨(Finset.range (2*n)).image f,?_,?_⟩
  · rw [Finset.card_image_of_injOn,Finset.card_range]
    intro i a j b e
    have x := Finset.mem_range.mp a
    have y := Finset.mem_range.mp b
    exact Nat.succ.inj (w.edge_unique x y e)
  intro x hx
  obtain ⟨i,h,rfl⟩ := Finset.mem_image.mp hx
  have k := Finset.mem_range.mp h
  have l : (i+1+1)/2 ≤ n := by omega
  have m : (i+1)/2 ≤ n := by omega
  refine ⟨w.reverse (Nat.zero_le _) m,w.apart k (fun _ => t),
    p _ (by omega) l,q _ m,?_⟩
  simp only [f,edge,w.early l,w.late m]
  exact across (by omega)

def spareStart (u : ℕ → ℕ) := insertHead 3 u

theorem Batch.spareOrder (p : Batch H d n (n+2) u v) (l : 4 ≤ u 0) :
    Ordered (n+1) (spareStart u) (turnBack v (n+2)) := by
  refine ⟨⟨show 0 < 2 by decide,?_,?_⟩,fun i _ => (p.late (n+2-i) (by omega)).2.1,?_,?_⟩
  · intro i h
    cases i with
    | zero => exact show 2%2 = 0 by decide
    | succ i => exact p.out.even i (by omega)
  · intro i j a b
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero =>
        have := p.out.mono (Nat.zero_le j) (by omega)
        change 2 < u j
        omega
      | succ i => exact p.out.strict i j (by omega) (by omega)
  · intro i j h _
    exact p.strict (n+2-j) (n+2-i) (by omega) (by omega)
  change u n < v (n+2-(n+1))
  have := p.sep
  have := p.spacing (show 0 < 1 by omega) (by omega)
  rw [show n+2-(n+1) = 1 by omega]
  omega

theorem Batch.spareExit (p : Batch H d n (n+2) u v)
    (l : 4 ≤ u 0) (h : H (u 0)) (e : v (n+2)+3 ≤ d) :
    Template false false false d H (2*n+2) (raisedPath d (n+1) (n+2) (spareStart u) v) := by
  have q := p.spareOrder l
  have t : spareStart u (n+1)+1 < turnBack v (n+2) (n+1) := by
    change u n+1 < v (n+2-(n+1))
    rw [show n+2-(n+1) = 1 by omega]
    have := p.sep
    have := p.spacing (show 0 < 1 by omega) (by omega)
    omega
  have f : ∀ i, 0 < i → i ≤ n+1 → H (spareStart u i) := by
    intro i a b
    cases i with
    | zero => omega
    | succ i =>
      change H (u i)
      rcases Nat.eq_zero_or_pos i with rfl|z
      · exact h
      exact p.marks.rest _ z (by omega)
  have w := q.skipFirst f (fun i _ => (p.late (n+2-i) (by omega)).2.2) t
  have := p.even
  have := (p.late (n+2) le_rfl).2.1
  rw [show 2*n+2 = 2*(n+1) by omega]
  exact q.raised.paid e (by change (d-v (n+2))%2 = 1; omega) w

end CubicHP.Ratio.Single
