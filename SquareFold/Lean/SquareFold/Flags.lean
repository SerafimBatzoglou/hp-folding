module

public import SquareFold.FiniteIndex

/-! Numerical consequence of the flag comparison in the manuscript.
The input hypotheses here are inequalities on actual integer counts. -/
@[expose] public section
namespace SquareFold.Middle

def root (r : ℤ) : ℤ := Nat.sqrt r.toNat

theorem lower_root {r z : ℤ} (h : z^2 ≤ r) : z ≤ root r := by
  have abs : z.natAbs ≤ Nat.sqrt r.toNat := by
    apply Nat.le_sqrt.mpr
    rw [Int.le_toNat ((sq_nonneg z).trans h),← sq,Nat.cast_pow,Int.natAbs_sq]
    exact h
  unfold root
  omega

/-- j includes 2m. -/
def top (J : ℤ) := (224 + root (224^2-672*J))/7

theorem top_bound {J u : ℤ} (h : 96*J ≤ 448*u-7*u^2) : u ≤ top J := by
  have b := lower_root (z := 7*u-224) (r := 224^2-672*J) (by linarith only [h])
  unfold top
  omega

def peakFlag (K : ℤ) := (3+root (9+4*K))/2

theorem flag_bound {i K : ℤ} (h : i*(i-3) ≤ K) : i ≤ peakFlag K := by
  have b := lower_root (z := 2*i-3) (r := 9+4*K) (by linarith only [h])
  unfold peakFlag
  omega

def expense (x y k i z : ℤ) :=
  let l := max 0 (x-k-i)
  let r := max 0 (x-k-z)
  2*(max 0 (k-i)*max 0 (k-z)+i*z) + min (4*l*r) (y*l)

/-- Dropping the upper bounds on i and i+z only weakens this test. -/
def flags (N L T b a u : ℤ) : Prop :=
  b < a →
    ∃ i z : ℤ, 0 ≤ z ∧ z ≤ i ∧ i*(i-3) ≤ 2*u-(N*L+2*a*b-T*(a+b)) ∧
      2*(v L T b a-4*u-2*(N-a)) + expense (N-a) (L-b) (2*b-L) i z ≤ 0

def allBetween (lo hi : ℤ) (p : ℤ → Bool) : Bool :=
  (List.range (hi+1-lo).toNat).all fun i => p (lo+i)

theorem between {lo hi z : ℤ} {p : ℤ → Bool} (ok : allBetween lo hi p = true)
    (l : lo ≤ z) (h : z ≤ hi) : p z = true := by
  have t := List.all_eq_true.mp ok (z-lo).toNat (List.mem_range.mpr (by omega))
  simpa only [show lo+↑(z-lo).toNat=z by omega] using t

/-- Since z ≤ i, each positive-part product is affine in z. -/
theorem product_line (B i z : ℤ) (ord : z ≤ i) :
    max 0 (B-i) * max 0 (B-z) = max 0 (B-i) * (B-z) := by
  by_cases h : B ≤ i
  · rw [max_eq_left (by omega : B-i ≤ 0),zero_mul,zero_mul]
  rw [max_eq_right (by omega : 0 ≤ B-z)]

def lineCost (x y k i z : ℤ) : ℤ :=
  let l := max 0 (x-k-i)
  let d := max 0 (k-i)
  min ((2*d*k+4*l*(x-k))+(2*i-2*d-4*l)*z)
      ((2*d*k+y*l)+(2*i-2*d)*z)

theorem affine {i z : ℤ} (x y k : ℤ) (ord : z ≤ i) :
    expense x y k i z = lineCost x y k i z := by
  unfold expense lineCost
  dsimp only
  rw [product_line k i z ord,mul_assoc 4,product_line (x-k) i z ord,add_min]
  congr 1 <;> ring

theorem ends {B C i z t : ℤ} (lo : 0 ≤ z) (ord : z ≤ i)
    (h : t < B+C*0) (g : t < B+C*i) : t < B+C*z := by
  by_cases pos : 0 ≤ C
  · linarith only [h,mul_nonneg pos lo]
  linarith only [g,mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge pos) (sub_nonneg.mpr ord)]

theorem extremes {i z x y k t : ℤ} (lo : 0 ≤ z) (ord : z ≤ i)
    (one : t < expense x y k i 0) (two : t < expense x y k i i) :
    t < expense x y k i z := by
  rw [affine _ _ _ (lo.trans ord)] at one
  rw [affine _ _ _ le_rfl] at two
  rw [affine _ _ _ ord]
  simp only [lineCost,lt_min_iff] at one two ⊢
  exact ⟨ends lo ord one.1 two.1,ends lo ord one.2 two.2⟩

def rejected (m N L T b a : ℤ) : Bool :=
  let U := top (j m N L T b a)
  let K := 2*U-(N*L+2*a*b-T*(a+b))
  decide (4*U < v L T b a) ||
    (decide (b < a) && allBetween 0 (peakFlag K) fun i =>
      let t := -2*(v L T b a-4*U-2*(N-a))
      decide (t < expense (N-a) (L-b) (2*b-L) i 0 ∧
              t < expense (N-a) (L-b) (2*b-L) i i))

variable {m N L T b a u : ℤ}

theorem rejected_false (possible : Possible m N L T b a u)
    (align : flags N L T b a u) (ok : rejected m N L T b a = true) : False := by
  have hu := top_bound possible.left
  simp only [rejected,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  rcases ok with small|⟨lt,all⟩
  · have := possible.right
    omega
  obtain ⟨i,z,lo,ord,lim,cost⟩ := align lt
  have hi := flag_bound (i := i) (K := 2*top (j m N L T b a)-(N*L+2*a*b-T*(a+b))) (by omega)
  have e := of_decide_eq_true (between all (by omega) hi)
  have bad := extremes lo ord e.1 e.2
  omega

end SquareFold.Middle
