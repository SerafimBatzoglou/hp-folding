module

public import CubicHP.ClimbLinks

/-! An ascending single. If the last secondary is penultimate it
pays for a possible covalent tip. Otherwise discard the first
secondary to keep the tip nonconsecutive. -/
@[expose] public section
namespace CubicHP.Ratio.Single
open Weave LocalPlan

/-- n and m are the *last indices*, and both sequences here are
in increasing time order. The first primary can be artificial. -/
structure Batch (H : ℕ → Prop) (d n m : ℕ) (u v : ℕ → ℕ) : Prop where
  start : H 0
  even : d%2 = 0
  out : Rhythm false u n
  marks : Marked H n u
  late : ∀ i ≤ m, v i < d ∧ v i % 2 = 1 ∧ H (v i)
  strict : ∀ i j, i < j → j ≤ m → v i < v j
  sep : u n < v 0

def turnBack (v : ℕ → ℕ) (k i : ℕ) := v (k-i)

def raisedPath (d n k : ℕ) (u v : ℕ → ℕ) :=
  finish (pair n u (turnBack v k)) (v k) d

def lastIndex (d n : ℕ) (v : ℕ → ℕ) :=
  if v (n+1) = d-1 then n else n+1

def basic (d n : ℕ) (u v : ℕ → ℕ) : Line :=
  raisedPath d n (lastIndex d n v) u v

variable {H : ℕ → Prop} {d n m i j k : ℕ} {u v : ℕ → ℕ}

namespace Batch

theorem of_samples (p : Samples H d (n+1) (m+1) u v) : Batch H d n m u v := by
  refine ⟨p.first,p.parity,⟨(p.early 0 (by omega)).1,fun _ l => (p.early _ (by omega)).2.1,
    fun _ _ a b => p.left _ _ a (by omega)⟩,
    ⟨fun _ _ l => (p.early _ (by omega)).2.2,.inl (p.early 0 (by omega)).2.2⟩,
    fun _ l => p.late _ (by omega),fun _ _ a b => p.right _ _ a (by omega),
    p.cross _ (by omega) _ (by omega)⟩

variable (p : Batch H d n m u v)
include p

theorem order (a : n ≤ k) (l : k ≤ m) : Ordered n u (turnBack v k) := by
  refine ⟨p.out,fun i _ => (p.late (k-i) (by omega)).2.1,?_,?_⟩
  · intro i j h r
    exact p.strict _ _ (by omega : k-j < k-i) (by omega)
  unfold turnBack
  rcases Nat.eq_zero_or_pos (k-n) with e|e
  · rw [e]
    exact p.sep
  exact p.sep.trans (p.strict _ _ e (by omega))

theorem links (a : n ≤ k) (l : k ≤ m) :
    Links (pair n u (turnBack v k)) H n 1 u (turnBack v k) :=
  (p.order a l).links p.marks (fun i _ => (p.late (k-i) (by omega)).2.2)

theorem raised (a : n ≤ k) (l : k ≤ m) :
    Raised (pair n u (turnBack v k)) (v k) := (p.order a l).raised

theorem spacing (e : i < j) (l : j ≤ m) : v i+2 ≤ v j := by
  have := p.strict _ _ e l
  have := (p.late i (by omega)).2.1
  have := (p.late j l).2.1
  omega

theorem noncov (a : n < k) (l : k ≤ m) : u n+1 < turnBack v k n := by
  have := p.spacing (show 0 < k-n by omega) (by omega)
  have := p.sep
  unfold turnBack
  omega

theorem full (a : n < k) (l : k ≤ m) :
    Wins (pair n u (turnBack v k)) (v k) H (2*n+1) :=
  (p.links a.le l).paid le_rfl (fun _ => p.noncov a l)

end Batch

theorem basic_ok (p : Batch H d n (n+1) u v) :
    Template false false false d H (2*n+1) (basic d n u v) := by
  have := p.even
  have last := p.late (n+1) le_rfl
  unfold basic lastIndex raisedPath
  split
  · rename_i e
    have := p.spacing (show n < n+1 by omega) le_rfl
    have := p.late n (by omega)
    have w : Wins (pair n u (turnBack v n)) (v n) H (2*n) :=
      (p.links le_rfl (by omega)).paid (by omega) (by omega)
    exact (p.raised le_rfl (by omega)).corner (by omega) (by omega) w p.start (e ▸ last.2.2)
  exact (p.raised (by omega) le_rfl).paid (by omega) (by omega) (p.full (by omega) le_rfl)

noncomputable def ordinarySingle : Painter := fun c i h =>
  basic (c.gap i) (h-1) (c.earlyTime i) (c.lateTime i (h+1))

theorem plain_works : Works .plain ordinarySingle := by
  intro c z i h g _ _ _ _ p
  obtain ⟨l,r⟩ := p
  cases h with
  | zero => omega
  | succ n =>
    have a := Batch.of_samples (r.samples g)
    rw [price,show 2*(n+1)-1 = 2*n+1 by omega]
    exact basic_ok a

end CubicHP.Ratio.Single
