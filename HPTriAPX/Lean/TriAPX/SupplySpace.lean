module
public import TriAPX.TurnSpace

/-! Coordinates relative to the midpoint of the roof, with the
column index starting at zero. The gate midpoint has the +M shift. -/
@[expose] public section
namespace TriAPX.Patch.Dimensions
variable (P : Dimensions)

def column (i : ℕ) := 100*((i : ℤ)+1)*P.M
def gate (i : ℕ) := P.column i+P.M
def supply (i : ℕ) := P.gate i-P.port-20-P.stripWidth true i

theorem columnGap {i j : ℕ} (h : i < j) :
    P.column i+100*P.M ≤ P.column j := by
  have := P.room
  unfold column
  rw [←add_mul]
  exact mul_le_mul_of_nonneg_right (by omega) (by omega)

theorem gateBounds {i : ℕ} (h : i < P.N) :
    101*P.M ≤ P.gate i ∧ P.gate i+199*P.M ≤ P.Z := by
  have := P.room
  unfold gate column Z
  have p := mul_le_mul_of_nonneg_right (show 100 ≤ 100*((i : ℤ)+1) by omega)
    (show 0 ≤ P.M by omega)
  have t := mul_le_mul_of_nonneg_right (show 100*((i : ℤ)+1)+200 ≤ 100*((P.N : ℤ)+2) by omega)
    (show 0 ≤ P.M by omega)
  rw [add_mul] at t
  omega

theorem supplyBounds {i : ℕ} (h : i < P.N) :
    100*P.M ≤ P.supply i ∧ P.supply i+P.stripWidth true i+199*P.M ≤ P.Z := by
  have := P.terminal
  have := P.room
  have := P.gateBounds h
  have := P.widthBound true i
  unfold supply
  omega

theorem supplyGap {i j : ℕ} (lt : i < j) :
    P.gate i+P.port+99*P.M ≤ P.supply j-10 ∧
      1000*P.E ≤ P.supply j-P.supply i := by
  have := P.terminal
  have := P.room
  have := P.columnGap lt
  have := P.widthBound true i
  have := P.widthBound true j
  unfold supply gate
  omega

def relative (f : Bool) (i : ℕ) :=
  if f then (if i < P.N then P.supply i else P.Z + P.reach true i) else -P.reach false i

theorem bounds (f : Bool) {i : ℕ} (h : i < P.count f) :
    if f then 2*P.K ≤ P.relative f i ∧ P.relative f i+P.stripWidth f i ≤ P.east
    else -P.west ≤ P.relative f i-P.stripWidth f i ∧ P.relative f i ≤ -2*P.K := by
  have := P.room
  have u := P.distances
  have w : 0 ≤ P.west ∧ 0 ≤ P.Z := by omega
  clear u
  cases f
  · have := P.limits false (Nat.zero_le i) h
    simp only [relative,Bool.false_eq_true,ite_false]
    omega
  simp only [relative,ite_true,east]
  split
  · rename_i low
    have := P.supplyBounds low
    omega
  rename_i low
  have := P.limits true (le_of_not_gt low) h
  omega

theorem spaced (f : Bool) {i j : ℕ} (lt : i < j) (h : j < P.count f) :
    200*P.E ≤ if f then P.relative f j-P.relative f i else P.relative f i-P.relative f j := by
  have := P.room
  cases f
  · have := P.spread false (Nat.zero_le i) lt h
    simp only [relative,Bool.false_eq_true,ite_false]
    omega
  simp only [relative,ite_true]
  by_cases b : j < P.N
  · simp only [b,lt.trans b,ite_true]
    exact le_trans (show 200*P.E ≤ 1000*P.E by omega) (P.supplyGap lt).2
  simp only [b,ite_false]
  by_cases p : i < P.N
  · simp only [p,ite_true]
    have := P.supplyBounds p
    have := P.widthBound true i
    have := P.limits true (le_of_not_gt b) h
    omega
  simp only [p,ite_false,add_sub_add_left_eq_sub]
  exact le_trans (show 200*P.E ≤ 1000*P.E by omega) (P.spread true (le_of_not_gt p) lt h)

end TriAPX.Patch.Dimensions
