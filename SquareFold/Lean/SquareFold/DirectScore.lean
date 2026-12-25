module

public import SquareFold.DirectInside

/-! Both a direct and an interior comparison at the same score. -/
@[expose] public section
namespace SquareFold.Units
open SquareHP Middle

variable {w : Word} {s t : Finset (Idx w)} {v m W : ℤ}

theorem Comparison.direct_score {reject : ChargeTest}
    (kind : reject = returns W ∨ (reject = offsetCuts W ∧ ShiftPrices s t v) ∨
        (reject = linked W ∧ SixPrices s t v ∧ Swing.PairPrices s t v ∧
          Swing.SmallRanksPrices s t v ∧ Swing.TriplePrices s t v) ∨ Extension reject s t v W)
    (site : SitePrices s t v)
    (ranks : Swing.RanksPrices s t v) (free : Swing.FreePrices s t v) (extra : ReturnPrices s t v)
    (swing : Swing.Prices s t v)
    (mass : MassReady s t v)
    (h : Comparison s t v) (d : Disjoint s t)
    (sides : Alignment.Sides s t) (ord : units t ≤ units s)
    (ms : m ≤ s.card) (mt : m ≤ t.card) (pos : 0 ≤ v)
    (pk : Priority (preferred s t) s t v)
    (both : CompletePrices s t v) (c : RealIncidence s t v)
    (a : ∀ g : units t < units s, Prior.Paid d g (fun _ => Prior.rule d g) v)
    (out : Direct.outer m s.card t.card W = true)
    (ok : Direct.inside (Sparse.band reject 0 64) m s.card t.card W = true) : W ≤ v := by
  have sound : SupplyReady (needFor .sparse) reject s t v W :=
    fun _ _ _ => Or.inr (Or.inr ⟨Or.inr ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨kind,site,ranks,free,extra⟩))),swing⟩,mass⟩)
  by_contra! low
  have par := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
  have m0 := par.1
  let p := h.products d (by omega) (by omega)
  have mat := p.both ord ms mt
  have bad := mat.failure low (by omega)
  let g := p.ledger ord ms mt
  have lim := (extra_bound low (by omega) (p.extra ord ms mt) mat).1
  have inc : Middle.v t.card (2*W-1) (units t) (units s) ≤ 4*((edges s t).card:ℤ) :=
    bad.possible.right
  have bound := total_most s t
  have cap := (h.budget d (by omega) ms mt pos low pk.peaks).q_cap
  have deep (size : W ≤ m) : Deep m
      (runCeiling m W (s.card-units s) (t.card-units t)+1)
      (j m s.card t.card (2*W-1) (units t) (units s))
      (most s t) (twiceCount s t) (highCost s t) := by
    apply h.depth_at d (by omega) ms mt _ low _
    · exact pk.cap low (size.trans ms) (size.trans mt)
    · unfold runCeiling
      omega
    unfold runCeiling
    omega
  have left := Int.ofNat_le.mpr (limits s).1
  have right := Int.ofNat_le.mpr (limits s).2
  have top := Int.ofNat_le.mpr (limits t).2
  obtain ⟨strict,small⟩ := Direct.interior out g.order left right g.cover top deep lim cap
    (both.direct_supply site ranks free extra swing mass d sides (by omega) ms mt low)
  have ck := Direct.accepted ok g.cover strict small left right lim bad.bound
  refine scan_excludes (restricted := .sparse) (reject := reject) deep ?_ (occupied_bound c low)
    (Prior.run_flags sides d low a) lim (by omega) cap ?_
    (both.supply_if sound d sides (by omega) ms mt low c a) ck
  · intro size
    apply h.demand d (by omega) ms mt _ low
    · exact pk.cap low (size.trans ms) (size.trans mt)
    unfold runCeiling
    omega
  exact fun size big dense => both.unequal d (by omega) ms mt low size big dense

end SquareFold.Units
