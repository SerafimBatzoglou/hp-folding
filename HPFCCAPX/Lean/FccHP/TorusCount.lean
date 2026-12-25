module

public import FccHP.TorusRim
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Card

/-! Count the surviving faces by arithmetic on the deleted centers. -/
@[expose] public section
namespace FccHP.Torus

instance decUp (p : Point) : Decidable (up p) := by unfold up; infer_instance
instance decDown (p : Point) : Decidable (down p) := by unfold down; infer_instance

def ups := Finset.univ.filter up
def downs := Finset.univ.filter down

theorem up_complement : Finset.univ.filter (fun p => ¬up p) =
    ({(0,0),(0,1),(1,0),(6,0),(6,1),(7,0),(12,0),(12,1),(13,0)} : Finset Point) := by
  ext p
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ,true_and,up,Finset.mem_insert,
    Finset.mem_singleton,Prod.ext_iff,Fin.ext_iff]
  omega

theorem down_complement : Finset.univ.filter (fun p => ¬down p) =
    ({(0,0),(6,0),(12,0)} : Finset Point) := by
  ext p
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ,true_and,down,Finset.mem_insert,
    Finset.mem_singleton,Prod.ext_iff,Fin.ext_iff]
  omega

theorem up_count : ups.card = 315 := by
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) up
  rw [up_complement,Finset.card_univ] at h
  have x : Fintype.card Point = 324 := by simp [Point,Coord]
  have l : ({(0,0),(0,1),(1,0),(6,0),(6,1),(7,0),(12,0),(12,1),(13,0)} : Finset Point).card = 9 :=
    by decide
  rw [l,x] at h
  exact Nat.add_right_cancel (show ups.card+9 = 315+9 from h)

theorem down_count : downs.card = 321 := by
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) down
  rw [down_complement,Finset.card_univ] at h
  have x : Fintype.card Point = 324 := by simp [Point,Coord]
  have l : ({(0,0),(6,0),(12,0)} : Finset Point).card = 3 := by decide
  rw [l,x] at h
  exact Nat.add_right_cancel (show downs.card+3 = 321+3 from h)

end FccHP.Torus
