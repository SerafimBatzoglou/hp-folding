module
public import Ratio.Table
public import Ratio.Cover

/-! The upper-bound test for individual leaves in certificate B. -/
@[expose] public section
namespace Ratio

def capTest (w : Flags) (u : ℕ) : Bool :=
  !w.isEmpty &&
    (decide (budget w + 7 < 2 * (u : ℤ) + 2 + left w + right w) ||
     (decide (w.length + 1 ≤ 35) &&
       costTest table (w.length + 1) (demand w) (3 * (w.length + 1) - (zeros w + u))))

theorem Fold.checked_upper {l r : ℕ} {ns : List ℕ} {u : ℕ}
    (f : Fold (spell l ns r)) (ok : capTest (ns.map flag) u) : f.score ≤ u := by
  simp only [capTest,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.length_map] at ok
  obtain ⟨ne,a|⟨bound,t⟩⟩ := ok
  · cases ns with
    | nil => contradiction
    | cons n ns =>
      have := f.conflict_gaps
      omega
  · have := f.component_cap _ (charge35 bound t)
    omega

/-- A numerical upper certificate and a lower construction uniform in
gap and tail lengths suffice for a direct leaf. -/
theorem direct_of_score {solve : Solver} {w : Flags} {u s : ℕ}
    (ok : capTest w u) (pay : 2 * u ≤ 3 * s)
    (lower : ∀ (l : ℕ) (ns : List ℕ) (r : ℕ), ns.map flag = w → s ≤ (solve (spell l ns r)).score) :
    Direct solve w := by
  intro l ns r eq f
  have upper := f.checked_upper (show capTest (ns.map flag) u by rw [eq]; exact ok)
  have := lower l ns r eq
  omega

end Ratio
