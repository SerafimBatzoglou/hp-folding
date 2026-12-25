module

public import HP3D.ReturnSplit

/-! The adaptive stopping rule has the tested mean even in the presence of another, disjoint family of observed rows. -/
@[expose] public section
namespace HP3D.Profile.Runs.Returns
open Finset Filter Topology
open scoped Classical


noncomputable section

variable {ι β : Type}

namespace Probe

variable [DecidableEq ι] [Fintype ι] [Fintype β] [Nonempty β]

variable {p : Probe ι β} {cap : ℕ}

omit [Fintype ι] [Fintype β] [Nonempty β] in
theorem later (fresh : p.Fresh cap) {i j m : ℕ} (a : i < j) (b : j+m ≤ cap+1)
    (x : ι → β) (u : β) :
    p.tail (Function.update x (p.row i) u) m j = p.tail x m j := by
  apply tail_congr
  intro k h g
  exact Function.update_of_ne (fresh i k (by omega) (by omega)) _ _

theorem average_tail (fresh : p.Fresh cap) (q : (ι → β) → ℕ → ℝ)
    (clear : ∀ i ≤ cap, ∀ z, Clear (p.row i) (fun x => q x z)) {m i : ℕ}
    (bound : i+m ≤ cap+1) :
    expect (fun x => q x (p.tail x m i)) =
      p.rates.more (fun j => expect (fun x => q x j)) m i := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih =>
    have c : Clear (p.row i) (fun x => q x (p.tail x m (i+1))) := by
      intro x u
      dsimp only
      rw [later fresh (show i < i+1 by omega) (by omega : i+1+m ≤ cap+1)]
      exact clear i (by omega) _ x u
    have z := clear_two (p.row i) (p.free i) (clear i (by omega) i) c
    rw [ih (by omega : i+1+m ≤ cap+1)] at z
    simp only [tail,apply_ite (q _),Rates.more]
    exact z

theorem average (fresh : p.Fresh cap) (q : (ι → β) → Side → ℝ)
    (clear : ∀ i ≤ cap, ∀ z, Clear (p.row i) (fun x => q x z)) :
    expect (fun x => q x (p.observe cap x)) =
      p.rates.test cap (fun j => expect (fun x => q x j)) := by
  let g := fun (b : Bool) (x : ι → β) => q x (p.tail x cap 1,b)
  have c (b : Bool) : Clear (p.row 0) (g b) := by
    intro x u
    unfold g
    rw [later fresh (by decide : 0 < 1) (by omega : 1+cap ≤ cap+1)]
    exact clear 0 (Nat.zero_le _) _ x u
  have e (b : Bool) : expect (g b) =
      p.rates.more (fun j => expect (fun x => q x (j,b))) cap 1 :=
    average_tail fresh (fun x j => q x (j,b))
      (fun i h z => clear i h (z,b)) (by omega)
  have a := clear_three (p.row 0) (p.free 0) p.extra p.implies
    (clear 0 (Nat.zero_le _) (0,false)) (c false) (c true)
  rw [e,e] at a
  refine Eq.trans (congrArg expect ?_) a
  funext x
  cases h : p.free 0 (x (p.row 0)) <;> cases j : p.extra (x (p.row 0)) <;>
    simp [observe,h,j,g]

end Probe

end

end HP3D.Profile.Runs.Returns
