module

public import SquareFold.FinalX
public import SquareFold.FinalAlternative
public import SquareFold.MixedGap14A27K11Z5
public import SquareFold.SharedGeometry

/-! Transfer the partner-side limits to the numerical comparison
in the order of their applicability. -/
@[expose] public section
namespace SquareFold.Mixed
open SquareHP SquareFold.Units Alignment Swing Swing.Arcs Large Middle
variable {w : Word} {A B D : Finset (Idx w)} {rev : Bool} {c W : ℤ}

theorem partner_size (right : B.card = 30) : ∀ j ∈ lengthsY rev A B, j ≤ 30 := by
  intro j i
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp i
  exact (Finset.card_le_card (partY_sub (rev := rev) (x := z) (A := A))).trans_eq right

theorem partner_tables (s : Sides A B) (d : Disjoint A B) (l : A ⊆ D) (r : B ⊆ D)
    (low : Low (Sites.board rev D) W) (small : W ≤ 22) (right : B.card = 30) :
    PairLimit (lengthsY rev A B) (finalY (units A) (B.card-(units B:ℤ))) := by
  have use {n a k L : ℕ} (g : GapGrid n a k L) (e : Enough A B W n a k L)
      (keep : B.card-units B ≤ n) {Z : ℤ} (z : 2*(L:ℤ)+((B.card-2*n:ℕ):ℤ) ≤ Z) :
      PairLimit (lengthsY rev A B) Z :=
    List.Pairwise.imp (fun h => le_trans h z) (selected_pair s d l r low e keep g)
  unfold finalY
  split_ifs
  · apply use gaps15_26_11_5 <;> first | omega | constructor <;> omega
  · apply use gaps15_25_11_6 <;> first | omega | constructor <;> omega
  · apply use gaps14_27_11_5 <;> first | omega | constructor <;> omega
  · exact strict_pair s d l r low small (by omega) right (by omega)
  · apply use gaps17_26_12_7 <;> first | omega | constructor <;> omega
  exact default_pair (partner_size right) le_rfl

theorem partner_solo (s : Sides A B) (d : Disjoint A B) (l : A ⊆ D) (r : B ⊆ D)
    (low : Low (Sites.board rev D) W) (small : W ≤ 22) (right : B.card = 30)
    (near : Near.Low (Sites.board rev D) 11) (y : Parts (lengthsY rev A B) c) :
    ∀ j ∈ lengthsY rev A B, (j:ℤ) ≤ finalSolo (units A) (B.card-(units B:ℤ)) := by
  intro j m
  have use {n a k L : ℕ} (g : Stop n a k L) (e : Enough A B W n a k L)
      (keep : B.card-units B ≤ n) {Z : ℤ} (z : 2*(L:ℤ)+((B.card-2*n:ℕ):ℤ) ≤ Z) :
      (j:ℤ) ≤ Z := by
    have := selected_cap s d l r low e keep g j m
    omega
  unfold finalSolo
  split_ifs
  · have b := (y.cap_excess (y_limit s d l r near y)).cap j m
    unfold shareY at b
    split_ifs at b <;> omega
  · apply use stop16_25_12_6 <;> first | omega | constructor <;> omega
  · rename_i either
    rcases either with t|t
    · apply use stop16_24_12_7 <;> first | omega | constructor <;> omega
    apply use stop19_25_13_7 <;> first | omega | constructor <;> omega
  have := partner_size right (rev := rev) (A := A) j m
  omega

end SquareFold.Mixed
