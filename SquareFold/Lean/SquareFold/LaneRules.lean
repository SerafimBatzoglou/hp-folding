module

public import SquareFold.LaneFlag

/-! One-hot ranks are tested against three masks. In addition to the color
mask we record the gaps forced to be unit and those forced to be long.
The scalar tests here make sense before interpreting the mask as a circle. -/
@[expose] public section
namespace SquareFold.Lane

def R : ℕ := 2^116

theorem room : R*2 < T := by decide

theorem space : R < T := by decide

theorem bank : T < B := by decide

structure Narrow (n x : ℕ) (f : ℕ → ℕ) : Prop where
  view : View n x f
  lim : ∀ i, i < n → f i < R

variable {n x y z : ℕ} {f g h : ℕ → ℕ}

namespace Narrow

theorem raw (l : x < B^n) (h : ∀ i, i < n → read x i < R) :
    Narrow n x (read x) := ⟨View.raw l,h⟩

theorem bound (p : Narrow n x f) (i : ℕ) (a : i < n) : f i < T :=
  (p.lim i a).trans space

theorem twice (p : Narrow n x f) (i : ℕ) (a : i < n) : f i * 2 < T :=
  (Nat.mul_le_mul_right 2 (p.lim i a).le).trans_lt room

theorem double (p : Narrow n x f) : View n (x*2) (fun i => f i*2) :=
  p.view.times _ (fun i a => (p.twice i a).trans bank)

theorem front_ok (p : Narrow n x f) : Narrow n (front n x) (fun i => first (f i)) :=
  ⟨front_view p.view (fun i a => (p.bound i a).le),
    fun i a => (first_le _).trans_lt (p.lim i a)⟩

theorem pop_ok (p : Narrow n x f) : Narrow n (pop n x) (fun i => tail (f i)) :=
  ⟨pop_view p.view (fun i a => (p.bound i a).le),
    fun i a => (tail_le _).trans_lt (p.lim i a)⟩

theorem active (p : Narrow n x f) : Flag n (nonzero n x) (fun i => decide (f i ≠ 0)) :=
  nonzero_flag p.view (fun i a => (p.bound i a).le)

theorem later (p : Narrow n x f) (q : Narrow n y g) :
    Flag n (gt n x y) (fun i => decide (g i < f i)) :=
  gt_flag p.view q.view p.bound q.bound

end Narrow

namespace Single

def hits (c a : ℕ) := decide (c &&& a ≠ 0)
def far (l a b : ℕ) := decide (a*2 < b) || hits l a
def near (s a b : ℕ) := decide ((s &&& a)*2 &&& b ≠ 0)

def allows (odd spend clear nearBoth left right : Bool) :=
  if spend then clear || (odd && nearBoth)
  else !odd || (left && right) || nearBoth

def free (odd spend clear nearBoth : Bool) :=
  (!spend && (odd || clear)) || (odd && nearBoth)

def bonus (odd spend left right : Bool) :=
  (spend && !odd).toNat + (spend && odd && left).toNat + (spend && odd && right).toNat

theorem bonus_le (o s l r : Bool) : bonus o s l r ≤ 2 := by
  cases o <;> cases s <;> cases l <;> cases r <;> decide

end Single

def hits (n c a : ℕ) := nonzero n (c &&& a)
def far (n l a b : ℕ) := gt n b (a*2) ||| hits n l a
def near (n s a b : ℕ) := nonzero n ((s &&& a)*2 &&& b)

theorem hits_ok (p : View n x f) (q : Narrow n y g) :
    Flag n (hits n x y) (fun i => Single.hits (f i) (g i)) :=
  nonzero_flag (p.band q.view) (fun i a => Nat.and_le_right.trans (q.bound i a).le)

theorem far_ok (p : View n x f) (q : Narrow n y g) (r : Narrow n z h) :
    Flag n (far n x y z) (fun i => Single.far (f i) (g i) (h i)) :=
  (gt_flag r.view q.double r.bound q.twice).bor (hits_ok p q)

theorem near_ok (p : View n x f) (q : Narrow n y g) (r : Narrow n z h) :
    Flag n (near n x y z) (fun i => Single.near (f i) (g i) (h i)) := by
  have m : Narrow n (x &&& y) (fun i => f i &&& g i) :=
    ⟨p.band q.view,fun i a => Nat.and_le_right.trans_lt (q.lim i a)⟩
  exact nonzero_flag (m.double.band r.view)
    (fun i a => Nat.and_le_right.trans (r.bound i a).le)

end SquareFold.Lane
