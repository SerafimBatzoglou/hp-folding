module

public import HP3D.DepthSelect

/-! Fix the same choice whenever a run length recurs. Each choice covers the exact price used in the comparison, including the infinite affine tail. -/
@[expose] public section
namespace HP3D.Profile.Runs.Depth
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


noncomputable section

def charge (j m : ℕ) := inRun (value (key j)) m

def CoversPrice (j m : ℕ) : Option (Block (key j).k) → Prop
  | none => charge j m=0 ∧ m ≤ 1024
  | some b => b.m=m ∧ (charge j m:ℤ) ≤ credit (key j) b.toChoice

theorem short_zero {t : Key} {m : ℕ} (p : t ∈ keys) (h : value t m=0) :
    m ≤ 1024 := by
  apply le_of_not_gt
  intro l
  have z := unit_bound p
  have u := (Key.data p).2.1
  have v := Nat.mul_le_mul_left t.unit (show 2 ≤ m+1-t.k by omega)
  have c : ¬m < 1024 := by omega
  have g : tail t m = 0 := (ite_eq_right c (t:=best t m) (e:=tail t m)).symm.trans h
  have w := Nat.sub_eq_zero_iff_le.mp g
  have r := (Nat.le_add_right _ _).trans w
  have : 131072*2 ≤ (131072:ℕ) :=
    ((Nat.mul_le_mul_right 2 z).trans v).trans r
  exact (by decide : ¬131072*2 ≤ (131072:ℕ)) this

theorem covers_price (j m : ℕ) : ∃ q, CoversPrice j m q := by
  by_cases p : 3 ≤ m
  · have e : charge j m ≤ best (key j) m := by
      simpa [charge,inRun,p] using certified j m
    rcases pickup (m:=m) (member j) with f|⟨b,h,g⟩
    · refine ⟨none,?_⟩
      rw [CoversPrice]
      have u := Nat.eq_zero_of_le_zero (e.trans f.le)
      refine ⟨u,short_zero (member j) ?_⟩
      rwa [charge,inRun,ite_eq_left p] at u
    refine ⟨some b,?_⟩
    rw [CoversPrice,g]
    exact ⟨h,Int.ofNat_le.mpr e⟩
  refine ⟨none,?_⟩
  rw [CoversPrice]
  exact ⟨by simp [charge,inRun,p],by omega⟩

def pick (j m : ℕ) := (covers_price j m).choose

theorem spec (j m : ℕ) : CoversPrice j m (pick j m) := (covers_price j m).choose_spec

theorem cash (j : ℕ) (e : j<12) (i : Gen) :
    (Bid.variableDepth j).money i = (charge j (z i):ℝ)/131072 := by
  rw [Bid.money,Bid.form,Formula.read,Formula.mul_price]
  change ((15625:ℤ):ℝ) * ((Field.variableDepth j).value (z i):ℝ) / 2048000000 = _
  rw [Field.value,Nat.mod_eq_of_lt e,charge]
  push_cast
  ring

theorem price (j : ℕ) (e : j<12) (m : ℕ) :
    selected (Bid.variableDepth j).money m = (charge j m:ℝ)/131072 := by
  rw [selected,cash j e,z]
  split
  · rfl
  rename_i h
  simp [charge,inRun,h]

theorem income_eq (j : ℕ) (e : j<12) (a : Gaps) :
    income (Bid.variableDepth j).money a =
    (((sizes 1 a).map (charge j)).sum:ℝ)/131072 := by
  have r (l : List ℕ) : total l (Bid.variableDepth j).money =
      ((l.map (charge j)).sum:ℝ)/131072 := by
    induction l with
    | nil => simp [total]
    | cons m l ih =>
      unfold total at *
      simp only [List.map_cons,List.sum_cons,price j e,ih,Nat.cast_add,add_div]
  rw [income,r]
  simp [cash j e,z,charge,inRun]

end

end HP3D.Profile.Runs.Depth
