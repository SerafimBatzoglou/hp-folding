module

public import SquareFold.Regrouped
public import SquareFold.OverlapScore

/-! Use the actual choices for all requested selection sizes,
including the finer indices omitted from the old request predicate. -/
@[expose] public section
namespace SquareFold
open SquareHP SquareFold.Units

namespace Plans

variable {base draw restore other : Candidate} {interval : (w : Word) → Fold w}

theorem common_prices (seed : Seeded base) (t : PaysWinner draw) (r : Prior.Pays restore)
    {w : Word} {c : ℕ} (fit : c ≤ cap w) :
    PriceObligation c ((regroup interval base draw restore other).middle w c) true := by
  let f := (regroup interval base draw restore other).middle w c
  have p : jointAt c f := (seed w c).more (combine draw (combine restore other) w c)
  have a : score c (draw w c) ≤ score c f := compare_draw draw w c base (combine restore other)
  have cen := winner_incidence t a
  have d := arms_disjoint w c
  refine ⟨⟨cut_le _ _ _ false (p.ordinary false),cut_le _ _ _ true (p.ordinary true),?_⟩,?_⟩
  · apply Joint.center p d (chosen fit).1
    intro h
    have z := cen h.1
    have b := center_edges (arms w c).1 (arms w c).2
    unfold allowance
    omega
  intro _
  exact Prior.flag_of_paid (Alignment.arm_sides w c) d p (all_prior r w c)

structure Corrected (p : Plans) : Prop extends Regrouped p where
  prices : ∀ {w : Word} {c : ℕ}, c ≤ cap w → PriceObligation c (p.middle w c) true

theorem corrected_of_winners (seed : Seeded base) (t : PaysWinner draw) (r : Prior.Pays restore)
    (interval : (w : Word) → Fold w) (other : Candidate) :
    (regroup interval base draw restore other).Corrected :=
  ⟨regrouped_of_winners seed t r interval other,common_prices seed t r⟩

variable {p : Plans} {w : Word} {i : Fin 292}

theorem Corrected.overlap_paid (a : p.Corrected)
    (ok : SquareFold.Middle.overlapIndex i = true) (fit : (entry i).1 ≤ cap w) :
    (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  obtain ⟨lo,hi⟩ := SquareFold.Middle.entry_bounds i
  obtain ⟨⟨prd⟩,f⟩ := obligation_of_cuts fit (by omega) (cut_of_price (a.prices fit))
  obtain ⟨ord,ms,mt,pop⟩ := chosen fit
  have test := SquareFold.Middle.chosen fit pop (SquareFold.Middle.overlap_checked ok)
  have mat := prd.both ord (Int.ofNat_le.mpr ms) (Int.ofNat_le.mpr mt)
  have bound := SquareFold.Middle.overlap_score test mat (prd.overlap_bound _ _ _) (f rfl)
  unfold score at bound
  omega

theorem Corrected.earned (a : p.Corrected)
    (ok : SquareFold.Middle.profilesLeft i = false) (fit : (entry i).1 ≤ cap w) :
    (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  cases e : SquareFold.Middle.finer i with
  | false => exact a.toRegrouped.paid e fit
  | true =>
    apply a.overlap_paid _ fit
    simpa [SquareFold.Middle.profilesLeft,e] using ok

def ProfilesLeft (p : Plans) : Prop :=
  ∀ i, SquareFold.Middle.profilesLeft i = true →
    ∀ w, (entry i).1 ≤ cap w →
      (special (entry i).1 → twoEnds w ∧ selected w (entry i).1 = hs w) →
      (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1)

theorem Corrected.finish (a : p.Corrected) (r : p.ProfilesLeft) : p.Middle := by
  intro i w fit g
  cases e : SquareFold.Middle.profilesLeft i with
  | false => exact a.earned e fit
  | true => exact r i e w fit g

end Plans

theorem corrected_exists :
    ∃ base draw restore : Candidate, ∀ (interval : (w : Word) → Fold w) (other : Candidate),
      (regroup interval base draw restore other).Corrected := by
  obtain ⟨base,draw,restore,s,t,r,_⟩ := regrouped_exists
  exact ⟨base,draw,restore,Plans.corrected_of_winners s t r⟩

theorem corrected_witness :
    ∃ p : Plans, p.Large ∧ ∀ i, Middle.profilesLeft i = false →
      ∀ w, (entry i).1 ≤ cap w →
        (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  obtain ⟨base,draw,restore,g⟩ := corrected_exists
  have a := g line base
  exact ⟨_,a.toRegrouped.toCentered.toBasic.large,fun _ n _ b => a.earned n b⟩

end SquareFold
