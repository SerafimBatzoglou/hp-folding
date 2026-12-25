module

public import HP3D.StreakBudget

/-! The exact three- and four-run tests on three and two independently shifted rows. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

namespace Trade
open Run Terminal

def endD := bothAt missed (negated (after missed))
def lastTwo := bothAt missed (after endD)
def three := bothAt firstD (after lastTwo)
def four := bothAt firstD (after (bothAt missed (after lastTwo)))
def fourM := bothAt Release.safePos
  (after (bothAt reserved (after (bothAt reserved (after Release.safePos)))))

def trio := meet below (sees three) (meet below Start (sees emptyTwo))
def quartet := meet below (sees four) (sees fourM)

abbrev next (z : Scene) := ahead.go z
abbrev prev (z : Scene) := before.go z
abbrev low (z : Scene) := below.go z

theorem end_iff : ∀ᶠ z in bulk, sees endD z ↔ D z ∧ ¬D (next z) := by
  filter_upwards [next_test] with z u
  rw [endD,signal_and,signal_not,next,D,u]

theorem last_iff : ∀ᶠ z in bulk, sees lastTwo z ↔ D z ∧ D (next z) ∧ ¬D (next (next z)) := by
  filter_upwards [next_test,ahead.via end_iff] with z u t
  rw [lastTwo,signal_and,← u,t]

theorem three_iff : ∀ᶠ z in bulk, sees three z ↔
    F z ∧ D (next z) ∧ D (next (next z)) ∧ ¬D (next (next (next z))) := by
  filter_upwards [next_test,ahead.via last_iff] with z u t
  rw [three,signal_and,← u,t]

theorem four_iff : ∀ᶠ z in bulk, sees four z ↔
    F z ∧ D (next z) ∧ D (next (next z)) ∧ D (next (next (next z))) ∧
      ¬D (next (next (next (next z)))) := by
  filter_upwards [next_test,ahead.via next_test,ahead.via (ahead.via last_iff)] with z u v t
  rw [four,signal_and,← u,signal_and,← v,t]

theorem four_targets : ∀ᶠ z in bulk, sees fourM (low z) ↔
    Y (low z) ∧ M (low (next z)) ∧ M (low (next (next z))) ∧ Y (low (next (next (next z)))) := by
  filter_upwards [below.via next_test,ahead.via (below.via next_test),
    ahead.via (ahead.via (below.via next_test)),forward,ahead.via forward,
    ahead.via (ahead.via forward)] with z a b c d e f
  unfold fourM low next
  rw [signal_and,← a,← d,signal_and,← b,← e,signal_and,← c,← f]

theorem flip : ∀ᶠ z in bulk, D z → D (next z) → M (low (next z)) →
    (erased (next z) ↔ ¬erased z) := by
  filter_upwards [advance,ahead.via alternate,ahead.undo] with z v a p d e g
  have u := a (v d e) g
  change prev (next z) = z at p
  unfold prev next at p
  rwa [p] at u

theorem previous_next : ∀ᶠ z in bulk, prev (next z) = z := ahead.undo
theorem next_previous : ∀ᶠ z in bulk, next (prev z) = z := before.undo

end Trade
end Scene
end
end HP3D.Profile
