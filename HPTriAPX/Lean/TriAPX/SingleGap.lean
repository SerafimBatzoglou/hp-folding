module
public import TriAPX.TourCost

/-! Single-level value gap for the generated binary word. Neither
alternative assumes any unspecified geometric or clock data. -/
@[expose] public section
namespace TriAPX.Patch
open Finset

namespace Single
variable (A : Single) (a : Assignment A.v)

theorem perfect (ok : failures A.F a = ∅) :
    (A.realize a).score = ceiling A.word ∧ optimum A.word = ceiling A.word := by
  have g := A.cost a
  rw [ok,card_empty,Nat.mul_zero,Nat.add_zero] at g
  exact ⟨le_antisymm ((A.realize a).score_le_ceiling A.isolated) g,
    le_antisymm (optimum_ceiling A.isolated) (g.trans (A.realize a).le_optimum)⟩

theorem completeness (yes : ∃ a, failures A.F a = ∅) : optimum A.word = ceiling A.word := by
  obtain ⟨u,h⟩ := yes
  exact (A.perfect u h).2

end Single

namespace GapParameters
variable (G : GapParameters) {v n : ℕ} (F : Formula v n) (live : 1 ≤ n) (sorted : F.Sorted)

theorem yes (sat : ∃ a, failures F a = ∅) :
    optimum (G.word F live sorted) = ceiling (G.word F live sorted) :=
  (G.host F live sorted).completeness sat

theorem separation (bound : F.Bounded G.d) :
    1 < G.K ∧ Isolated (G.word F live sorted) ∧
    0 < ceiling (G.word F live sorted) ∧
    ceiling (G.word F live sorted) ≤ upperRate G.labels.bound*n ∧
    ((∃ a, failures F a = ∅) → optimum (G.word F live sorted) = ceiling (G.word F live sorted)) ∧
    (F.Far G.g → G.K * optimum (G.word F live sorted) ≤
      (G.K-1) * ceiling (G.word F live sorted)) := by
  obtain ⟨h,p,b⟩ := G.shape F live sorted
  exact ⟨G.large,h,p,b,G.yes F live sorted,fun far => (G.no F live sorted bound far).2.2⟩

theorem distinguish (bound : F.Bounded G.d) (f : Fold (G.word F live sorted))
    (h : Approx f 1 G.K) :
    ((∃ a, failures F a = ∅) → highScore f G.K) ∧
    (F.Far G.g → ¬highScore f G.K) :=
  ⟨fun sat => high_of_saturation G.large (G.shape F live sorted).2.1
    (G.yes F live sorted sat) h,fun far => (G.no F live sorted bound far).reject f⟩

theorem recover (bound : F.Bounded G.d) (sat : ∃ a, failures F a = ∅)
    (f : Fold (G.word F live sorted)) (h : Approx f 1 G.K) :
    G.g*(failures F (G.decode F live sorted f)).card < n :=
  G.transfer F live sorted bound f ((G.distinguish F live sorted bound f h).1 sat)

end GapParameters
end TriAPX.Patch
