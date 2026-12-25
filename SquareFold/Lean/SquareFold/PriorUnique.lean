module

public import SquareFold.PriorPart

/-! At any fixed alignment, each partner tip labels exactly
one marked column in its row. The plain following both ends
has a simultaneous predecessor on the two sides. -/
@[expose] public section
namespace SquareFold.Alignment
open SquareHP SquareFold.Units

theorem filter_unique {α β : Type} {L : List α} {f : α → Option β}
    (n : (L.filterMap f).Nodup) {x y : α} {z : β} (i : x ∈ L) (j : y ∈ L)
    (a : f x = some z) (b : f y = some z) : x = y := by
  induction L with
  | nil => contradiction
  | cons t L ih =>
    rw [List.filterMap_cons] at n
    rcases List.mem_cons.mp i with rfl|ii
    · rcases List.mem_cons.mp j with rfl|j
      · rfl
      rw [a] at n
      exact ((List.nodup_cons.mp n).1 (List.mem_filterMap.mpr ⟨_,j,b⟩)).elim
    rcases List.mem_cons.mp j with rfl|j
    · rw [b] at n
      exact ((List.nodup_cons.mp n).1 (List.mem_filterMap.mpr ⟨_,ii,a⟩)).elim
    apply ih _ ii j
    cases h : f t <;> rw [h] at n
    · exact n
    exact (List.nodup_cons.mp n).2

def flank (rev : Bool) : Aligned → Tab := if rev then Prod.snd else Prod.fst
def labelAt (rev : Bool) (z : Aligned) := (flank rev z).slot.partner

variable {w : Word} {A B : Finset (Idx w)} {d : Disjoint A B} {h : units B < units A}
  {k : ℕ} {p q : Aligned}

theorem column_projection (d : Disjoint A B) (h : units B < units A) (k : ℕ) (rev : Bool) :
    List.IsRotated (reading d h rev).cells ((columnsAt d h k).map (flank rev)) := by
  have e : (reading d h false).cells.length = ((reading d h true).cells.rotate k).length := by
    rw [List.length_rotate,Reading.cell_count,Reading.cell_count,
      (parameters d h false).1,(parameters d h true).1]
  cases rev with
  | false =>
    rw [columnsAt,Reading.alignedCells,flank,ite_eq_right (by decide),List.map_fst_zip e.le]
  | true =>
    rw [columnsAt,Reading.alignedCells,flank,ite_eq_left rfl,List.map_snd_zip e.ge]
    exact ⟨k,rfl⟩

theorem aligned_predecessor (i : p ∈ columnsAt d h k) :
    ∃ z ∈ columnsAt d h k, Precedes z.1 p.1 ∧ Precedes z.2 p.2 := by
  have r (v : Bool) := closed_map ((closed_cells _).rotate (column_projection d h k v))
  have g : Closed (fun a b => Precedes a.1 b.1 ∧ Precedes a.2 b.2) (columnsAt d h k) := by
    apply List.isChain_iff_getElem.mpr
    intro j e
    exact ⟨List.isChain_iff_getElem.mp (r false) j e,List.isChain_iff_getElem.mp (r true) j e⟩
  exact g.previous i

theorem column_unique {rev : Bool} {t : ℤ} (i : p ∈ columnsAt d h k) (j : q ∈ columnsAt d h k)
    (a : labelAt rev p = some t) (b : labelAt rev q = some t) : p = q := by
  have r := (column_projection d h k rev).map Cell.slot
  rw [Reading.slots] at r
  have u := (r.perm.filterMap Slot.partner).nodup_iff
  have n := (rows (reading d h rev).positive).2.nodup_iff.mp (inventories (disjoint d rev)).2.2.1
  have z := u.mp n
  rw [List.filterMap_map,List.filterMap_map] at z
  exact filter_unique z i j a b

end SquareFold.Alignment
