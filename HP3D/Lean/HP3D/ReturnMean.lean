module

public import HP3D.ReturnTable

/-! The integer mean for independent rows, evaluated by conditioning on the first failure. The two directions use 8 and 6 rows. -/
@[expose] public section
namespace HP3D.Profile.Runs.Returns
open Finset Filter Topology
open scoped Classical


def pair (lo : ℕ) := 3*lo
def triple (lo : ℕ) := 4*lo-1000

def rest (lo : ℕ) (p : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, i => p i
  | m+1, i => (3000-pair lo)*3000^m*p i + pair lo*rest lo p m (i+1)

def side (lo m : ℕ) (p : Side → ℕ) :=
  (3000-pair lo)*3000^m*p (0,false) +
  (pair lo-triple lo)*rest lo (fun i => p (i,false)) m 1 +
  triple lo*rest lo (fun i => p (i,true)) m 1

def mean (lo : ℕ) (p : Side → Side → ℕ) :=
  side lo 7 (fun i => side lo 5 (p i))

theorem mul_add_le (c : ℕ) {a b d : ℕ} (h : a+b ≤ d) :
    c*a+c*b ≤ c*d := by rw [← mul_add]; exact Nat.mul_le_mul_left _ h

theorem rest_super (lo : ℕ) {p q r : ℕ → ℕ} (h : ∀ i, p i + q i ≤ r i)
    (m i : ℕ) : rest lo p m i + rest lo q m i ≤ rest lo r m i := by
  induction m generalizing i with
  | zero => exact h i
  | succ m ih =>
    simp only [rest]
    rw [add_add_add_comm]
    exact Nat.add_le_add (mul_add_le _ (h i)) (mul_add_le _ (ih _))

theorem side_super (lo m : ℕ) {p q r : Side → ℕ} (h : ∀ i, p i + q i ≤ r i) :
    side lo m p + side lo m q ≤ side lo m r := by
  unfold side
  rw [add_add_add_comm,add_add_add_comm (_*_) (_*_)]
  refine Nat.add_le_add (Nat.add_le_add (mul_add_le _ (h _)) (mul_add_le _ ?_))
    (mul_add_le _ ?_)
  · exact rest_super lo (fun i => h (i,false)) _ _
  exact rest_super lo (fun i => h (i,true)) _ _

def raise (i j : Side) := (event i j).toNat

theorem mean_step (lo k : ℕ) (hk : 17 ≤ k) (plus hh : Bool) :
    mean lo (pay k plus hh) + mean lo raise ≤ mean lo (pay (k+2) plus hh) := by
  apply side_super
  intro i
  exact side_super _ _ (pay_step k hk plus hh i)

def meets (lo v w k : ℕ) (plus hh : Bool) :=
  (v*k+w*hh.toNat)*3000^14 ≤ mean lo (pay k plus hh)*1000000

def both (p : Bool → Bool → Bool) :=
  p false false && p false true && p true false && p true true

theorem both_spec {p : Bool → Bool → Bool} (h : both p = true) (b c : Bool) :
    p b c = true := by
  simp only [both,Bool.and_eq_true] at h
  cases b <;> cases c <;> tauto

def pass (lo v w : ℕ) : Bool :=
  decide (lo ≤ 1000) && decide (2*v*3000^14 ≤ mean lo raise*1000000) &&
    Check.every 18 (fun i => both fun a b => decide
      ((v*(i+1)+w*b.toNat)*3000^14 ≤ mean lo (pay (i+1) a b)*1000000))

theorem pass_spec {lo v w : ℕ} (h : pass lo v w = true) (k : ℕ) (hk : 0 < k)
    (plus hh : Bool) : meets lo v w k plus hh := by
  simp only [pass,Bool.and_eq_true,decide_eq_true_eq,Check.every_spec] at h
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases c : k ≤ 18
    · have z := of_decide_eq_true (both_spec (h.2 (k-1) (by omega)) plus hh)
      simpa only [meets,Nat.sub_add_cancel hk] using z
    have d := ih (k-2) (by omega) (by omega)
    have e := mean_step lo (k-2) (by omega) plus hh
    have a := Nat.mul_le_mul_right 1000000 e
    rw [Nat.sub_add_cancel (by omega : 2 ≤ k)] at a
    unfold meets at d ⊢
    calc
      _ = (v*(k-2)+w*hh.toNat)*3000^14 + 2*v*3000^14 := by
        conv => lhs; rw [← Nat.sub_add_cancel (by omega : 2 ≤ k)]
        ring
      _ ≤ _ := (Nat.add_le_add d h.1.2).trans (by rwa [add_mul] at a)

end HP3D.Profile.Runs.Returns
