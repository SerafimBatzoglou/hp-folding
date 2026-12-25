module

public import HP3D.CTest
public import HP3D.Transfers

/-! Balanced tetrahedra. Rows are black corners, columns white corners.
The four mixed edges are a b / c d. Each edge code seen from black is
twice the number of exterior whites plus the mark bit. -/
@[expose] public section
namespace HP3D.Check

def other (a : ℕ) := 2*(2-a/2)+a%2

def bRow (h i j : ℕ) := get bTable (36*h+6*i+j) 252
def bFee (row x : ℕ) := get row x 14
def bRaw (h i j x : ℕ) := bFee (bRow h i j) x
def priceB (h i j x : ℕ) : ℤ := (bRaw h i j x : ℤ) - 2048

def eRaw (a h i j k l m : ℕ) :=
  if a = 2 then get eTable (8*(4*h+2*i+j)+(4*k+2*l+m)) 11 else 0

def priceE (a h i j k l m : ℕ) : ℤ :=
  (eRaw a h i j k l m : ℤ) - eRaw a h j i k m l

def live (row : ℕ) (p : ℕ → Bool) :=
  every 18 fun i => (bFee row i == 16383) || p i

def bTest (a b c d p q r s : ℕ) :=
  live p fun x => live q fun y => live r fun z => live s fun w =>
  decide (8192 +
    eRaw a (x/9) (b%2) (x/3%3) (z/9) (c%2) (z/3%3) +
    eRaw b (x/9) (a%2) (x%3) (w/9) (d%2) (w/3%3) +
    eRaw c (y/9) (d%2) (y/3%3) (z/9) (a%2) (z%3) +
    eRaw d (y/9) (c%2) (y%3) (w/9) (b%2) (w%3) ≤
    bFee p x + bFee q y + bFee r z + bFee s w +
    eRaw a (x/9) (x/3%3) (b%2) (z/9) (z/3%3) (c%2) +
    eRaw b (x/9) (x%3) (a%2) (w/9) (w/3%3) (d%2) +
    eRaw c (y/9) (y/3%3) (d%2) (z/9) (z%3) (a%2) +
    eRaw d (y/9) (y%3) (c%2) (w/9) (w%3) (b%2))

def bCases (a b c d : ℕ) :=
  bTest a b c d (bRow 1 a b) (bRow 1 c d)
    (bRow 0 (other a) (other c)) (bRow 0 (other b) (other d))

def bSlice (a : ℕ) :=
  every 6 fun b => every 6 fun c => every 6 fun d => bCases a b c d

set_option maxHeartbeats 10000000 in
section
private theorem slice0 : bSlice 0 := by decide +kernel
private theorem slice1 : bSlice 1 := by decide +kernel
private theorem slice2 : bSlice 2 := by decide +kernel
private theorem slice3 : bSlice 3 := by decide +kernel
private theorem slice4 : bSlice 4 := by decide +kernel
private theorem slice5 : bSlice 5 := by decide +kernel
end

theorem b_all : every 6 bSlice := by
  rw [every_spec]
  intro a ha
  have h : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact slice0
  · exact slice1
  · exact slice2
  · exact slice3
  · exact slice4
  · exact slice5

set_option maxHeartbeats 5000000 in
theorem b_perm :
    every 2 fun h => every 6 fun i => every 6 fun j =>
    every 2 fun x => every 3 fun y => every 3 fun z =>
      decide (bRaw h i j (9*x+3*y+z) = bRaw h j i (9*x+3*z+y)) := by
  decide +kernel

theorem e_bound (a h i j k l m : ℕ) : eRaw a h i j k l m < 2048 := by
  unfold eRaw
  split
  · exact get_lt _ _ 11
  · decide


theorem b_nonneg {a b c d x y z w : ℕ}
    (ha : a < 6) (hb : b < 6) (hc : c < 6) (hd : d < 6)
    (hx : x < 18) (hy : y < 18) (hz : z < 18) (hw : w < 18) :
    priceE a (x/9) (b%2) (x/3%3) (z/9) (c%2) (z/3%3) +
    priceE b (x/9) (a%2) (x%3) (w/9) (d%2) (w/3%3) +
    priceE c (y/9) (d%2) (y/3%3) (z/9) (a%2) (z%3) +
    priceE d (y/9) (c%2) (y%3) (w/9) (b%2) (w%3) ≤
    priceB 1 a b x + priceB 1 c d y + priceB 0 (other a) (other c) z +
      priceB 0 (other b) (other d) w := by
  have t := b_all
  simp only [every_spec,bSlice,bCases,bTest,live,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at t
  have b₁ := e_bound a (x/9) (b%2) (x/3%3) (z/9) (c%2) (z/3%3)
  have b₂ := e_bound b (x/9) (a%2) (x%3) (w/9) (d%2) (w/3%3)
  have b₃ := e_bound c (y/9) (d%2) (y/3%3) (z/9) (a%2) (z%3)
  have b₄ := e_bound d (y/9) (c%2) (y%3) (w/9) (b%2) (w%3)
  unfold priceE priceB bRaw
  rcases t a ha b hb c hc d hd x hx with r|u
  · omega
  rcases u y hy with r|v
  · omega
  rcases v z hz with r|s
  · omega
  rcases s w hw with r|r <;> omega

end HP3D.Check
