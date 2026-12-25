module

public import SquareFold.BasicMiddle
public import SquareFold.SpacedScore

/-! Retain the actual incidence of the selected centers in the
alignment estimate. Passing to the minimum of two coarser upper
bounds would discard the information used by the matrix. -/
@[expose] public section
namespace SquareFold
open SquareHP SquareFold.Units

theorem winner_incidence {draw : Candidate} (pay : PaysWinner draw)
    {w : Word} {c : ℕ} {f : Fold w} (cmp : score c (draw w c) ≤ score c f) :
    RealIncidence (arms w c).1 (arms w c).2 (score c f) := by
  intro h
  have d := arms_disjoint w c
  have bound : Alignment.Bound d h (score c f) := by
    apply Alignment.from_parts d h (u := true)
    intro k hk
    apply Alignment.priced_lists (Alignment.arm_sides w c) d h true k _ (le_max_left _ _)
    refine ⟨(Alignment.physical_geometry (Alignment.arm_sides w c) d h true k).entries,?_⟩
    intro i P _ _ gt
    have z := Alignment.winningList_covers w c h hk i
    have e := pay w c (gt.trans_le z)
    unfold score at cmp
    change Alignment.bill _ (Alignment.drawnList d h true k i) ≤ _
    omega
  obtain ⟨u,g⟩ := bound
  have t := Alignment.directed d h u (p := (edges (centers (arms w c).1) (arms w c).2).card)
    (T := 2*score c f+1) g
  have n : 0 ≤ (Alignment.reading d h false).countFlags * (Alignment.reading d h true).countFlags :=
    mul_nonneg (Alignment.flags_nonneg _) (Alignment.flags_nonneg _)
  unfold directedCost
  omega

namespace Plans
open SquareFold.Middle (covered finer spaced flagRest)

structure Centered (p : Plans) : Prop extends Basic p where
  incidence : ∀ {w : Word} {c : ℕ} {f : Fold w} {e : Bool}, p.Request c f e →
    RealIncidence (arms w c).1 (arms w c).2 (score c f)

theorem centered_of_winner {base draw : Candidate} (seed : Seeded base) (pay : PaysWinner draw)
    (interval : (w : Word) → Fold w) (other : Candidate) :
    (combinedPlans interval base (combine draw other)).Centered :=
  ⟨basic_of_winner seed pay interval other,fun r => winner_incidence pay r.covers_candidate⟩

variable {p : Plans} {i : Fin 292} {w : Word}

theorem Centered.spaced_paid (a : p.Centered) (ok : spaced i = true)
    (fit : (entry i).1 ≤ cap w) :
    (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  by_contra! short
  have req := Request.mid (p := p) i (SquareFold.Middle.spaced_group ok) w fit short
  obtain ⟨⟨prd⟩,_⟩ := a.obligation req
  obtain ⟨ord,ms,mt,pop⟩ := chosen fit
  have test := SquareFold.Middle.chosen fit pop (SquareFold.Middle.spaced_checked ok)
  have mat := prd.both ord (Int.ofNat_le.mpr ms) (Int.ofNat_le.mpr mt)
  have bound := SquareFold.Middle.spaced_score test mat
    (prd.spaced _ _ _ (a.incidence req))
  have := (SquareFold.Middle.entry_bounds i).2
  unfold score at bound
  omega

theorem Centered.earned (a : p.Centered) (ok : covered i = true) (fit : (entry i).1 ≤ cap w) :
    (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  rcases Bool.or_eq_true_iff.mp ok with h|h
  · exact a.paid h fit
  exact a.spaced_paid h fit

def Rest (p : Plans) : Prop :=
  ∀ i, flagRest i = true → ∀ w, (entry i).1 ≤ cap w →
    let c := (entry i).1
    let f := p.middle w c
    paid f (selected w c) < (entry i).2 → Flag (arms w c).1 (arms w c).2 (score c f)

theorem Centered.finish (a : p.Centered) (flags : p.Rest) (detail : p.Finer) : p.Middle := by
  apply a.middle _ detail
  intro i m w fit
  have h : finer i = false := by simpa [SquareFold.Middle.needsFlag] using
    (Bool.and_eq_true_iff.mp m).2
  cases e : covered i with
  | false => exact flags i (by simp [flagRest,e,h]) w fit
  | true => exact fun l => (l.not_ge (a.earned e fit)).elim

end Plans

theorem centered_exists :
    ∃ base draw : Candidate, Seeded base ∧ PaysWinner draw ∧
      ∀ (interval : (w : Word) → Fold w) (other : Candidate),
        (combinedPlans interval base (combine draw other)).Centered := by
  obtain ⟨base,seed⟩ := seeded_exists
  obtain ⟨draw,pay⟩ := Directed.winner_exists
  exact ⟨base,draw,seed,pay,Plans.centered_of_winner seed pay⟩

end SquareFold
