module

public import SquareFold.PriorUsage

/-! Keep the preceding column attached to each current column.
Both projections preserve multiplicity, including at the seam. -/
@[expose] public section
namespace SquareFold.Prior
open SquareHP Alignment SquareFold.Units

abbrev ReadingZ := Reading ℤ ℤ
abbrev CellZ := Cell ℤ ℤ
abbrev Window := CellZ × CellZ

def windows (R : ReadingZ) := R.cells.zip (prevs R.cells)

theorem now (R : ReadingZ) : (windows R).map Prod.fst = R.cells :=
  List.map_fst_zip (prevs_length _).ge

theorem before_perm (R : ReadingZ) : ((windows R).map Prod.snd).Perm R.cells := by
  rw [windows,List.map_snd_zip (prevs_length _).le]
  exact List.rotate_perm _ _

theorem now_sum (R : ReadingZ) (f : CellZ → ℤ) :
    tally (windows R) (fun t => f t.1) = tally R.cells f := by
  have a := congrArg (fun L => tally L f) (now R)
  simpa only [tally,List.map_map,Function.comp_def] using a

theorem before_sum (R : ReadingZ) (f : CellZ → ℤ) :
    tally (windows R) (fun t => f t.2) = tally R.cells f := by
  simpa only [tally,List.map_map,Function.comp_def] using tally_perm (before_perm R) f

def oneY (R : ReadingZ) (c : CellZ) := zeroOpt isOne (R.tag c)
def twoY (R : ReadingZ) (c : CellZ) := countMark (R.tag c) - oneY R c
def blocked (c : CellZ) := zeroOpt bit c.prior
def xBit (S : Finset ℤ) (c : CellZ) : ℤ := if c.slot.center-2 ∈ pairs S then 1 else 0

theorem one_sum (R : ReadingZ) : tally R.cells (oneY R) = 2*(R.b:ℤ)-R.size := by
  rw [← Reading.singleton_count,← tally_flat,← R.tag_list,sum_some]
  rfl

theorem two_sum (R : ReadingZ) : tally R.cells (twoY R) = R.size - R.b := by
  have q := congrArg (fun L => tally L (countMark ∘ stamp R.single)) R.slots
  change tally (R.cells.map Cell.slot) _ = tally (row R.order) _ at q
  rw [(row_price R.single R.positive).1] at q
  have a : tally R.cells (fun c => countMark (R.tag c)) = (R.b:ℤ) := by
    simpa only [tally,List.map_map,Function.comp_def,Reading.tag,Reading.b] using q
  unfold twoY
  rw [tally_sub,one_sum,a]
  omega

theorem blocked_sum (R : ReadingZ) : tally R.cells blocked = R.countFlags := by
  rw [Reading.countFlags,flags,← tally_perm R.run_perm,sum_some]
  rfl

variable {w : Word} {A B : Finset (Idx w)} (d : Disjoint A B) (h : units B < units A)

theorem x_sum (rev : Bool) :
    tally (reading d h rev).cells (xBit (X rev A)) = (A.card:ℤ)-units A := by
  let S := X rev A
  let f := fun x => if x-2 ∈ pairs S then (1:ℤ) else 0
  have t := tally_perm (center_perm (reading d h rev)) f
  rw [tip_order] at t
  obtain ⟨a,b,_,_⟩ := inventories (apart_tips d rev)
  have z : tally (reading d h rev).cells (xBit S) = ∑ x ∈ tips S, f x := by
    unfold tally at t
    rw [List.map_map,← List.sum_toFinset _ a,b] at t
    exact t
  rw [z]
  have e := both_sum S (fun _ => 1)
  simp only [bothSites,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one,
    tip_count,S,X_count,X_card] at e
  unfold f S
  omega

end SquareFold.Prior
