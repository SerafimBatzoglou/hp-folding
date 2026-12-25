module

public import HP3D.RegularRates

/-! Sums over H runs with a three-step affine tail. Isolate the unbounded part using exact excess mass, leaving finitely many bounded indicators. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical
noncomputable section

def Continues (p : Price) := ∃ d : ℝ, ∀ m : ℕ, 1024 ≤ m → p (.run (m+3)) = p (.run m) + d

def keyOf (m : ℕ) := if m < 1024 then m else 1024+(m-1024)%3

theorem key_lt (m : ℕ) : keyOf m < 1027 := by unfold keyOf; split <;> omega

def remainder (p : Price) (d : ℝ) (m : ℕ) := selected p m - d/3 * ((m-2:ℕ):ℝ)

theorem keyed {p : Price} {d : ℝ}
    (h : ∀ m : ℕ, 1024 ≤ m → p (.run (m+3)) = p (.run m) + d) (m : ℕ) :
    remainder p d m = remainder p d (keyOf m) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases a : m < 1027
    · rw [show keyOf m = m by unfold keyOf; split <;> omega]
    obtain ⟨m,rfl⟩ : ∃ k, m = k+3 := ⟨m-3,by omega⟩
    have e : keyOf (m+3) = keyOf m := by unfold keyOf; split_ifs <;> omega
    rw [e,← ih m (by omega)]
    simp only [remainder,selected,show 3 ≤ m by omega,show 3 ≤ m+3 by omega,ite_true,
      h m (by omega),Nat.cast_sub (show 2 ≤ m+3 by omega),
      Nat.cast_sub (show 2 ≤ m by omega),Nat.cast_add,Nat.cast_ofNat]
    ring

def isKey (i m : ℕ) := decide (keyOf m = i)

theorem each_key {p : Price} {d : ℝ}
    (h : ∀ m : ℕ, 1024 ≤ m → p (.run (m+3)) = p (.run m) + d) (l : List ℕ) :
    total l p = d/3 * excess l +
      ∑ i ∈ range 1027, remainder p d i * l.countP (isKey i) := by
  unfold total excess
  induction l with
  | nil => simp
  | cons m l ih =>
    simp only [List.map_cons,List.sum_cons,ih,Nat.cast_add,List.countP_cons,
      isKey,decide_eq_true_eq,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,mul_add,sum_add_distrib]
    have e : ∑ i ∈ range 1027, remainder p d i * (if keyOf m = i then 1 else 0) =
        remainder p d m := by
      rw [keyed h m]
      simp [mem_range,key_lt m]
    rw [e]
    unfold remainder
    ring

theorem regular_total (L : Limit) {p : Price} (h : Continues p) :
    ∃ v, Regular L (fun a => total (sizes 1 a) p) v := by
  obtain ⟨d,h⟩ := h
  have reg := Regular.sum (L:=L) (range 1027)
    (p:=fun i a => remainder p d i * (sizes 1 a).countP (isKey i))
    (f:=fun i => remainder p d i * L.rate (event (isKey i)))
    fun i _ => (regular_event L (isKey i)).mul _
  simp only [each_key h]
  exact ⟨_,((regular_excess L).mul _).add reg⟩

theorem Formula.continues (p : Formula) : Continues p.read := by
  refine ⟨((eval Field.slope p:ℤ):ℝ)/2048000000,?_⟩
  intro m h
  simp only [Formula.read,Formula.price,z,p.stable m h,Int.cast_add,add_div]

theorem full_continues : Continues full := by
  refine ⟨1,fun m h => ?_⟩
  simp only [full,inside]
  exact_mod_cast (show columns (m+3) = columns m + 1 by unfold columns; split_ifs <;> omega)

theorem blocked_continues : Continues blocked := by
  refine ⟨0,fun m h => ?_⟩
  simp only [blocked,inside,add_zero]
  congr 1
  unfold columns
  split_ifs <;> omega

end
end HP3D.Profile.Runs
