module

public import SquareFold.DemandTest

/-! Assemble the bounds on the same two selections and score.
All parameters of the integer tests are covered by the comparison. -/
@[expose] public section
namespace SquareFold.Units
open SquareHP Middle

variable {w : Word} {s t : Finset (Idx w)} {v m W : ℤ}

theorem Comparison.demand_score {depth : ℕ} (h : Comparison s t v) (d : Disjoint s t)
    (sides : Alignment.Sides s t) (ord : units t ≤ units s)
    (ms : m ≤ s.card) (mt : m ≤ t.card) (pos : 0 ≤ v)
    (pk : Priority (preferred s t) s t v)
    (c : RealIncidence s t v)
    (a : ∀ g : units t < units s, Prior.Paid d g (fun _ => Prior.rule d g) v)
    (ok : Filters.checked demandTest depth m s.card t.card (2*W-1) = true) :
    W ≤ v := by
  by_contra! low
  have par := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
  have m0 := par.1
  let p := h.products d (by omega) (by omega)
  have mat := p.both ord ms mt
  have bad := mat.failure low par.2.1
  let g := p.ledger ord ms mt
  have ck := Filters.accepted ok g.cover g.order bad.possible bad.bound
  have lim := (extra_bound low par.2.1 (p.extra ord ms mt) mat).1
  have inc : Middle.v t.card (2*W-1) (units t) (units s) ≤ 4*((edges s t).card:ℤ) :=
    bad.possible.right
  have bound := total_most s t
  have cap := (h.budget d (by omega) ms mt pos low pk.peaks).q_cap
  refine demand_excludes ?_ ?_ (occupied_bound c low) (Prior.run_flags sides d low a) lim (by omega) cap ck
  · intro size
    apply h.depth_at d (by omega) ms mt _ low _
    · exact pk.cap low (size.trans ms) (size.trans mt)
    · unfold runCeiling
      omega
    unfold runCeiling
    omega
  intro size
  apply h.demand d (by omega) ms mt _ low
  · exact pk.cap low (size.trans ms) (size.trans mt)
  unfold runCeiling
  omega

end SquareFold.Units
