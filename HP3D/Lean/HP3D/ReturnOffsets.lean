module

public import HP3D.ReturnIndependent

/-! Independent shift assignments on a common board. The source offset is arbitrary and every row may participate in many joins. -/
@[expose] public section
namespace HP3D.Profile.Runs.Returns
open Finset Filter Topology
open scoped Classical


noncomputable section

variable {ι β : Type}

namespace Probe

variable [DecidableEq ι] [Fintype ι] [Fintype β] [Nonempty β]

def Separated (p q : Probe ι β) :=
  p.Fresh 7 ∧ q.Fresh 5 ∧ ∀ i ≤ 7, q.Away 5 (p.row i)

variable {p q : Probe ι β}

omit [Fintype ι] [Fintype β] [Nonempty β] in
theorem unchanged {j : ι} {m : ℕ} (a : p.Away m j) (x : ι → β) (u : β) :
    p.observe m (Function.update x j u) = p.observe m x :=
  p.congr (fun k h => Function.update_of_ne (a k h) _ _)

theorem joint (a : Separated p q) (f : Side → Side → ℝ) :
    expect (fun x => f (p.observe 7 x) (q.observe 5 x)) = p.rates.reward q.rates f := by
  have c (i : ℕ) (h : i ≤ 7) (z : Side) :
      Clear (p.row i) (fun x => f z (q.observe 5 x)) := by
    intro x u
    dsimp only
    rw [unchanged (a.2.2 i h)]
  have d (z : Side) :
      expect (fun x => f z (q.observe 5 x)) = q.rates.test 5 (f z) := by
    have u := average a.2.1 (fun _ j => f z j) (fun _ _ _ _ _ => rfl)
    simpa only [expect.const] using u
  rw [average a.1 (fun x i => f i (q.observe 5 x)) c]
  simp only [d,Rates.reward]

structure Source (ι β : Type) where
  row : ι
  back : β → Probe ι β
  front : β → Probe ι β
  valid : ∀ b, Separated (back b) (front b)
  disjoint : ∀ b, (back b).Away 7 row ∧ (front b).Away 5 row

namespace Source

variable (s : Source ι β)

def value (f : Side → Side → ℝ) (x : ι → β) :=
  f ((s.back (x s.row)).observe 7 x) ((s.front (x s.row)).observe 5 x)

theorem condition_value (f : Side → Side → ℝ) :
    expect (s.value f) =
      expect (fun b => (s.back b).rates.reward (s.front b).rates f) := by
  rw [condition s.row]
  apply congrArg expect
  funext b
  simp only [value,Function.update_self,unchanged (s.disjoint b).1,unchanged (s.disjoint b).2]
  exact joint (s.valid b) f

def Ready (lo : ℕ) (δ : ℝ) :=
  ∀ b, Available lo 7 δ (s.back b).rates ∧ Available lo 5 δ (s.front b).rates

theorem bound {lo v w : ℕ} (a : (lo,v,w) ∈ menu) {δ : ℝ} (e : 0 ≤ δ)
    (r : s.Ready lo δ) (k : ℕ) (h : 0 < k) (plus hh : Bool) :
    ((v:ℝ)*k+w*hh.toNat)/1000000 ≤ expect (s.value (payment k plus hh)) + 56*δ*k := by
  rw [condition_value]
  have u := expect.mono (α:=β)
    (f:=fun _ => ((v:ℝ)*k+w*hh.toNat)/1000000)
    (g:=fun b => (s.back b).rates.reward (s.front b).rates (payment k plus hh) + 56*δ*k)
    (fun b => robust a k h plus hh e (r b).1 (r b).2)
  simpa only [expect.add,expect.const] using u

end Source
end Probe

end

end HP3D.Profile.Runs.Returns
