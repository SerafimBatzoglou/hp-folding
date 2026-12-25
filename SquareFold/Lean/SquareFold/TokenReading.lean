module

public import SquareFold.TokenMerge

/-! Realize the two token readings from disjoint sets of word
indices. Only Y units change their grouping in the reverse row. -/
@[expose] public section
namespace SquareFold.Alignment
open SquareHP SquareFold.Units

variable {w : Word} {A B : Finset (Idx w)}

def inventory (A B : Finset (Idx w)) (rev : Bool) :=
  ordered (X rev (centers A)) (tips (X rev B))

def hasFlag (L : List (ℤ ⊕ ℤ)) (p : Piece ℤ ℤ) : Bool :=
  match (ys p.run).getLast? with
  | none => false
  | some y => decide (y+1 ∈ (pieces L).map Piece.plain)

theorem disjoint (d : Disjoint A B) (rev : Bool) :
    Disjoint (X rev (centers A)) (tips (X rev B)) := by
  rw [Finset.disjoint_left]
  intro z i j
  obtain ⟨x,h,rfl⟩ := Finset.mem_image.mp i
  obtain ⟨y,m,e⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp j).1
  exact Finset.disjoint_left.mp d (center_sub A h) (coord_inj rev e ▸ m)

theorem inventory_counts (d : Disjoint A B) (rev : Bool) :
    (xs (inventory A B rev)).length = units A ∧
    (ys (inventory A B rev)).length = units B := by
  have e := sizes_eq (disjoint d rev)
  rw [X_card,center_card,tip_count,X_count] at e
  exact e

theorem inventory_mass (d : Disjoint A B) (rev : Bool) :
    tally (ys (inventory A B rev)) (mass (single (X rev B))) = B.card := by
  obtain ⟨_,_,i,e⟩ := inventories (disjoint d rev)
  rw [inventory,tally,← List.sum_toFinset _ i,e,tip_mass,X_card]

def reading (d : Disjoint A B) (h : units B < units A) (rev : Bool) : Reading ℤ ℤ where
  order := inventory A B rev
  single := single (X rev B)
  flagged := hasFlag (inventory A B rev)
  positive := by
    obtain ⟨l,r⟩ := inventory_counts d rev
    rw [net,l,r]
    omega

theorem parameters (d : Disjoint A B) (h : units B < units A) (rev : Bool) :
    (reading d h rev).a = units A ∧ (reading d h rev).b = units B ∧
    (reading d h rev).size = (B.card:ℤ) :=
  ⟨(inventory_counts d rev).1,(inventory_counts d rev).2,inventory_mass d rev⟩

def directions (d : Disjoint A B) (h : units B < units A) (u : Bool) :=
  (reading d h false).adjusted (reading d h true) u

theorem prepared (d : Disjoint A B) (h : units B < units A) (u : Bool) :
    target (units A) (units B) B.card +
      (reading d h false).countFlags * (reading d h true).countFlags ≤ directions d h u := by
  obtain ⟨a,b,l⟩ := parameters d h false
  obtain ⟨c,e,r⟩ := parameters d h true
  have z := (reading d h false).estimate (reading d h true) u
    (a.trans c.symm) (b.trans e.symm) (l.trans r.symm)
  rw [a,b,l] at z
  exact z

theorem directed (d : Disjoint A B) (h : units B < units A) (u : Bool)
    {T p : ℤ} (g : directions d h u ≤ 2*units A*T+4*p) :
    Middle.v B.card T (units B) (units A) +
      (reading d h false).countFlags * (reading d h true).countFlags ≤ 4*p := by
  have z := (prepared d h u).trans g
  unfold target at z
  unfold Middle.v
  linarith only [z]

end SquareFold.Alignment
