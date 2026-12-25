module

public import SquareFold.FlagBudget
public import SquareFold.PlainGap
public import SquareFold.AlignSums

/-! Charge each flag to its last partner in the original token
inventory, using rotation to preserve multiplicity at the seam. -/
@[expose] public section
namespace SquareFold.Alignment
open SquareFold.Units

def atPlain (L : List (ℤ ⊕ ℤ)) (y : ℤ) : ℤ :=
  if y+1 ∈ (pieces L).map Piece.plain then 1 else 0

theorem atPlain_nonneg (L : List (ℤ ⊕ ℤ)) (T : List ℤ) :
    0 ≤ tally T (atPlain L) := by
  rw [← tally_empty T]
  apply tally_mono
  intro y _
  unfold atPlain
  split <;> omega

theorem piece_flag (L : List (ℤ ⊕ ℤ)) (s : ℤ → Bool) (p : Piece ℤ ℤ) :
    zeroOpt bit (gather s (hasFlag L) p) ≤ tally (ys p.run) (atPlain L) := by
  have n := atPlain_nonneg L (ys p.run)
  unfold gather
  split
  · change (if hasFlag L p then (1:ℤ) else 0) ≤ _
    unfold hasFlag
    cases e : (ys p.run).getLast? with
    | none => exact n
    | some y =>
      obtain ⟨T,h⟩ := List.getLast?_eq_some_iff.mp e
      rw [h,tally_append]
      simpa [tally,atPlain] using atPlain_nonneg L T
  exact n

theorem piece_partners (ps : List (Piece ℤ ℤ)) (f : ℤ → ℤ) :
    tally (ys (unfoldRow ps)) f = tally ps (fun p => tally (ys p.run) f) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change tally (ys (tokens p ++ unfoldRow ps)) f = tally (ys p.run) f + _
    rw [ys,List.filterMap_append,tally_append]
    exact congrArg (tally (ys p.run) f + ·) ih

theorem count_atPlain {L : List (ℤ ⊕ ℤ)} (h : 0 < net L) (s : ℤ → Bool) :
    flags (groups s (hasFlag L) L) ≤ tally (ys L) (atPlain L) := by
  rw [flags,groups,sum_some,tally_perm (ys_cycle h).perm,piece_partners]
  exact tally_mono fun p _ => piece_flag L s p

theorem count_exposed {S T : Finset ℤ} (d : Disjoint (tips S) (tips T))
    (h : 0 < net (ordered (tips S) (tips T))) (g : FourApart (tips S)) (s : ℤ → Bool) :
    flags (groups s (hasFlag (ordered (tips S) (tips T))) (ordered (tips S) (tips T))) ≤
      (exposedTips S T).card := by
  let L := ordered (tips S) (tips T)
  have n := count_atPlain h s
  obtain ⟨_,_,i,e⟩ := inventories d
  rw [tally,← List.sum_toFinset _ i,e] at n
  apply n.trans
  let R := (tips T).filter (fun y => y+1 ∈ (pieces L).map Piece.plain)
  have b : R.card ≤ (exposedTips S T).card := by
    apply Finset.card_le_card_of_injOn (· + 1)
    · intro y j
      obtain ⟨m,p⟩ := Finset.mem_filter.mp j
      exact Finset.mem_filter.mpr ⟨plain_center d h p,by simpa using (Finset.mem_sdiff.mp m).1,
        plain_gap d h g p⟩
    intro x _ y _ z
    exact add_right_cancel z
  unfold atPlain
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  exact Int.ofNat_le.mpr b

end SquareFold.Alignment
