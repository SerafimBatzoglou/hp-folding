module

public import HP3D.SkewInvoice

/-! The phase-independent column and hole counts are additive on whole runs. Their discrepancies at a cut are uniformly bounded. -/
@[expose] public section
namespace HP3D.Profile.Runs.Skew
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


def width (m : ℕ) := if nonsingle m then middle m+2 else 0
def blank (m : ℕ) := if nonsingle m then (live m).toNat+(two m).toNat else 0

def cols (a : Gaps) := Depth.collect width (sizes 1 a)
def gaps (a : Gaps) := Depth.collect blank (sizes 1 a)

theorem measure (l : List ℕ) (r : Bool) :
    (pattern r l).length=Depth.collect width l ∧ holes (pattern r l)=Depth.collect blank l := by
  induction l generalizing r with
  | nil => exact ⟨rfl,rfl⟩
  | cons m l ih =>
    rw [pattern]
    by_cases h : nonsingle m
    · rw [ite_eq_left h,List.length_append,holes_append,(shape ..).1,(shape ..).2,
        (ih _).1,(ih _).2]
      simp [Depth.collect,width,blank,h]
    rw [ite_eq_right h,(ih r).1,(ih r).2]
    simp [Depth.collect,width,blank,h]

theorem bounded (m : ℕ) : width m*2 ≤ m+2 ∧ m ≤ width m*2+1 ∧
    width m ≤ m ∧ blank m ≤ 2 := by
  have x (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide
  have := x (live m)
  have := x (two m)
  simp only [width,blank,nonsingle,middle,decide_eq_true_eq]
  split_ifs <;> omega

theorem cols_le (a : Gaps) : cols a ≤ a.length+1 := by
  rw [cols,← sum_sizes]
  generalize sizes 1 a = l
  induction l with
  | nil => exact le_rfl
  | cons m l ih => exact Nat.add_le_add (bounded m).2.2.1 ih

theorem gaps_le (a : Gaps) : gaps a ≤ cols a := by
  have g := measure (sizes 1 a) true
  rw [cols,gaps,← g.1,← g.2]
  exact List.countP_le_length

theorem combine (a b : Gaps) :
    cols a+cols b ≤ cols (a++b)+3 ∧ cols (a++b) ≤ cols a+cols b+3 ∧
    gaps a+gaps b ≤ gaps (a++b)+4 ∧ gaps (a++b) ≤ gaps a+gaps b+2 := by
  obtain ⟨u,v,x,y,_,g,h,l⟩ := Columns.splice a b
  simp only [cols,gaps,Depth.collect,g,h,l,List.map_append,List.map_cons,List.map_nil,
    List.sum_append,List.sum_cons,List.sum_nil]
  have := bounded x
  have := bounded (1+y)
  have := bounded (x+y)
  omega

end HP3D.Profile.Runs.Skew
