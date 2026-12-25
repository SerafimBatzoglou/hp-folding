module

public import SquareFold.BlockBridge
public import SquareFold.SoloCase

/-! The same plans pay for one additional request. -/
@[expose] public section
namespace SquareFold
open SquareHP SquareFold.Units

namespace Middle
def afterSolo (i : Fin 292) := afterBlocks i && decide (i ≠ 25)

theorem solo_list :
    ((List.finRange 292).filter afterSolo).map Fin.val =
      List.range 24 ++ [29,30,290,291] := by decide +kernel

theorem afterSolo_count :
    ((List.finRange 292).filter afterSolo).length = 28 ∧
    ((List.finRange 292).filter fun i => !afterSolo i).length = 264 := by decide +kernel
end Middle

def CoveredSolo (w : Word) : Prop :=
  CoveredBlocks w ∨ (61 ≤ budget w ∧ ∃ i, entry i = (request (budget w),target (budget w)) ∧
    Middle.afterSolo i = false)

namespace Plans
variable {p : Plans} {w : Word} {i : Fin 292}

theorem WithBlocks.solo_earned (a : p.WithBlocks)
    (ok : SquareFold.Middle.afterSolo i = false) (fit : (entry i).1 ≤ cap w) :
    (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  cases e : SquareFold.Middle.afterBlocks i with
  | false => exact a.blocks_earned e fit
  | true =>
    have h : i = 25 := by simpa [SquareFold.Middle.afterSolo,e] using ok
    subst i
    exact a.extra_paid (SquareFold.Middle.solo_sound _) SquareFold.Middle.solo25 fit

def AfterSolo (p : Plans) : Prop :=
  ∀ i, SquareFold.Middle.afterSolo i = true →
    ∀ w, (entry i).1 ≤ cap w →
      (special (entry i).1 → twoEnds w ∧ selected w (entry i).1 = hs w) →
      (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1)

theorem WithBlocks.solo_finish (a : p.WithBlocks) (r : p.AfterSolo) : p.Middle := by
  intro i w fit g
  cases e : SquareFold.Middle.afterSolo i with
  | false => exact a.solo_earned e fit
  | true => exact r i e w fit g

theorem WithBlocks.solo_competes (a : p.WithBlocks)
    (sm : p.small = smallSearch (Circle.interval Circle.Search.pick))
    (w : Word) (h : CoveredSolo w) (g : Fold w) :
    69*g.score ≤ 200*(p.run w).score := by
  by_cases z : CoveredBlocks w
  · exact a.blocks_competes sm w z g
  obtain ⟨mid,i,eq,ok⟩ := h.resolve_left z
  have top : budget w < 151 := lt_of_not_ge fun u => z (Or.inr (Or.inl u))
  exact payment_suffices mid (by omega) eq (a.solo_earned ok) g

end Plans

theorem solo_words :
    ∃ p : Plans, p.WithBlocks ∧ ∀ w, CoveredSolo w →
      ∃ f : Fold w, Binary.decode w (p.answer w) = some f ∧ legal w f.pos ∧
        ∀ q, legal w q → 69 * contacts w q ≤ 200 * contacts w f.pos := by
  obtain ⟨base,draw,restore,peak,extra,g⟩ := blocks_exists
  let p := regroup (Circle.interval Circle.Search.pick) base draw restore (combine peak (combine extra base))
  have a : p.WithBlocks := g _ _
  refine ⟨p,a,fun w h => ⟨Binary.normalized (p.run w),Binary.roundtrip _,walk_ok _,?_⟩⟩
  intro q legalQ
  rw [contacts_score,Binary.preserves]
  change 69 * contacts w (asFold q legalQ).pos ≤ _
  rw [contacts_score]
  exact a.solo_competes rfl w h (asFold q legalQ)

end SquareFold
