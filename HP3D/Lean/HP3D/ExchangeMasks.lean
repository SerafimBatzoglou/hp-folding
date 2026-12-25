module

public import HP3D.ExchangeReady

/-! Split the two source types by whether the target's predecessor needs the free third-row guard. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

namespace Exchange
open Run Terminal

def one := bothAt unitGap (negated (previous missed))
def afterD := bothAt unitGap (previous missed)
def last := bothAt one (negated (after reserved))
def checked := bothAt afterD (negated (after reserved))
def clear := negated missed

def firstPair := meet below Mid (sees last)
def firstTriple := triple 0 (-1) middle checked empty
def secondTriple := meet (same (-1) 0) (meet below NL (sees one)) (sees clear)
def secondFour := meet (same (-1) 0) (triple 0 (-1) nL afterD empty) (sees clear)
def midEvent := restrict (fun z => guard (below.go z)) inner
def endEvent := restrict (fun z => guard (below.go z)) outer

theorem split_event : Split event midEvent endEvent := by
  filter_upwards [mid_iff,long_iff] with z m n
  refine ⟨and_or_left,fun a b => ?_⟩
  exact (n.mp b.2.1).2.2 (m.mp a.2.1).2

theorem labels : ∀ᶠ z in bulk, (sees one z ↔ Single z ∧ ¬D (before.go z)) ∧
    (sees afterD z ↔ Single z ∧ D (before.go z)) ∧
    (sees last z ↔ sees one z ∧ ¬M (ahead.go z)) ∧
    (sees checked z ↔ sees afterD z ∧ ¬M (ahead.go z)) := by
  filter_upwards [previous_test,next_test] with z p n
  simp only [last,checked,one,afterD,signal_and,signal_not,Single,D,M,p,n]
  exact ⟨Iff.rfl,Iff.rfl,trivial,trivial⟩

theorem free_at : ∀ᶠ z in bulk, sees empty ((same 2 (-1)).go z) ↔
    ¬M (below.go (before.go (below.go z))) := by
  filter_upwards [after_below,slant.combine below] with z a b
  rw [empty,signal_not,a,b]
  rfl

private theorem logic_mid (a b c d e : Prop) :
    (((a ∧ (b → c)) ∧ d ∧ e) ↔ (d ∧ (a ∧ ¬b) ∧ e) ∨ (d ∧ ((a ∧ b) ∧ e) ∧ c)) ∧
    ((d ∧ (a ∧ ¬b) ∧ e) → ¬(d ∧ ((a ∧ b) ∧ e) ∧ c)) := by
  grind

private theorem logic_end (a b c d e : Prop) :
    (((a ∧ (b → c)) ∧ d ∧ e) ↔ ((d ∧ a ∧ ¬b) ∧ e) ∨ ((d ∧ (a ∧ b) ∧ c) ∧ e)) ∧
    (((d ∧ a ∧ ¬b) ∧ e) → ¬((d ∧ (a ∧ b) ∧ c) ∧ e)) := by
  grind

theorem split_mid : Split midEvent firstPair firstTriple := by
  filter_upwards [below.via labels,free_at] with z v n
  simp only [midEvent,restrict,inner,guard,firstPair,meet,firstTriple,triple,
    show same 1 0 = below from rfl,← show Mid = sees middle from rfl,v.1,v.2.2.1,
    v.2.2.2,v.2.1,n]
  exact logic_mid _ _ _ _ _

theorem split_end : Split endEvent secondTriple secondFour := by
  filter_upwards [below.via labels,free_at] with z v n
  simp only [endEvent,restrict,outer,guard,secondTriple,secondFour,meet,triple,
    show same 1 0 = below from rfl,show same (-1) 0 = below.inverse from rfl,
    ← show NL = sees nL from rfl,clear,signal_not,← show D = sees missed from rfl,v.1,v.2.1,n]
  exact logic_end _ _ _ _ _

end Exchange
end Scene
end
end HP3D.Profile
