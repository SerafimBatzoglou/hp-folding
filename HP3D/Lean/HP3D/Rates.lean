module

public import HP3D.Window

/-! Packed Bellman inequalities for arbitrary 22-bit potentials. -/
@[expose] public section
namespace HP3D.Lower.Menu
open HP3D.Parallel

structure Rate where
  a : ℕ
  b : ℕ
  c : ℕ

def borrow : Rate := ⟨47,9,12⟩
def layers : Rate := ⟨199,60,50⟩

def Small (r : Rate) := r.a ≤ 200 ∧ r.b ≤ 60 ∧ r.c ≤ 50

def ones (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => ones x k + (if x.testBit k then 1 else 0)

def bonus (r : Rate) (p : Bool) (i j : Tile) (x : ℕ) :=
  r.c*(inside j + crossing p i j) + r.b * ones x (size j)

def pay (r : Rate) (p : Bool) (i j : Tile) (x : ℕ) :=
  3585 + bonus r p i j x - r.a * size j

def offer (d : Pages) (r : Rate) (p : Bool) (i : Tile) (x : ℕ) (j : Tile) :=
  if x &&& mask j p = 0 then
    source d p i x + target d p j x + stripe (pay r p i j x)
  else 0

def combine (f : Tile → ℕ) :=
  f 0 ||| f 1 ||| f 2 ||| f 3 ||| f 4 ||| f 5 ||| f 6 ||| f 7

def test (d : Pages) (r : Rate) (p : Bool) (i : Tile) (x : ℕ) : Bool :=
  (combine (offer d r p i x) &&& stripe 4096) == stripe 4096

def Wins (d : Pages) (r : Rate) :=
  ∀ (p : Bool) (i : Tile) (m : ℕ), ∃ j : Tile, m &&& mask j p = 0 ∧
    r.a * size j + potential d (!p) j (m >>> size j) ≤
      potential d p i m + bonus r p i j m

theorem ones_le (x n : ℕ) : ones x n ≤ n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [ones]; split <;> omega

theorem ones_mod (x : ℕ) {n : ℕ} (h : n ≤ 10) : ones (x % 1024) n = ones x n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have e : (x % 1024).testBit k = x.testBit k := by
      rw [show 1024 = 2^10 by decide,Nat.testBit_mod_two_pow,decide_eq_true (show k < 10 by omega),
        Bool.true_and]
    rw [ones,ones,ih (by omega),e]

theorem constants : ∀ p i j, mask j p < 1024 ∧ inside j + crossing p i j ≤ 42 := by
  decide +kernel

theorem eligible (p : Bool) (j : Tile) (m : ℕ) : m % 1024 &&& mask j p = m &&& mask j p := by
  have h := (constants p 0 j).1
  have t : m &&& mask j p < 2^10 := Nat.and_lt_two_pow m h
  have e := Nat.and_mod_two_pow (a:=m) (b:=mask j p) (n:=10)
  rw [Nat.mod_eq_of_lt t,Nat.mod_eq_of_lt (show mask j p < 2^10 from h)] at e
  exact e.symm

theorem pay_bound {r : Rate} (h : Small r) (p : Bool) (i j : Tile) (x : ℕ) :
    pay r p i j x ≤ 6285 ∧ pay r p i j x + r.a * size j = 3585 + bonus r p i j x := by
  obtain ⟨a,b,c⟩ := h
  have l := (bounds j p).2.1
  have := Nat.mul_le_mul a l
  have := Nat.mul_le_mul b ((ones_le x _).trans l)
  have := Nat.mul_le_mul c (constants p i j).2
  unfold pay bonus
  omega

theorem combined {f : Tile → ℕ} {k : ℕ} (h : (combine f).testBit k = true) :
    ∃ j, (f j).testBit k = true := by
  simp only [combine,Nat.testBit_or,Bool.or_eq_true] at h
  rcases h with ((((((h|h)|h)|h)|h)|h)|h)|h <;> exact ⟨_,h⟩

theorem pick {d : Pages} {r : Rate} {p : Bool} {i : Tile} {x : ℕ}
    (h : test d r p i x) (z : ℕ) :
    ∃ j, (offer d r p i x j).testBit (12+13*(z%4096)) = true := by
  have t := (flag (stripe 4096) (z%4096)).mpr
    (by rw [stripe_spec (by decide) (by omega)])
  unfold test at h
  have u := congrArg (fun n : ℕ => n.testBit (12+13*(z%4096))) (eq_of_beq h)
  simp only [Nat.testBit_and,t,Bool.and_true] at u
  exact combined u

theorem check_offer {d : Pages} {r : Rate} (hr : Small r) {p : Bool} {i j : Tile}
    {x : ℕ} (hx : x < 1024) (z : ℕ)
    (h : (offer d r p i x j).testBit (12+13*(z%4096)) = true) :
    x &&& mask j p = 0 ∧
    r.a * size j + potential d (!p) j ((x+1024*z) >>> size j) ≤
      potential d p i (x+1024*z) + bonus r p i j x := by
  unfold offer at h
  split at h
  case isFalse => simp at h
  refine ⟨by assumption,?_⟩
  obtain ⟨l,e⟩ := pay_bound hr p i j x
  have s (n : ℕ) (u : n < 4096) : digit (source d p i x) n ≤ 511 := by
    have b := source_digit d p i hx n
    rw [Nat.mod_eq_of_lt u] at b
    rw [b]; exact potential_le ..
  have t (n : ℕ) (u : n < 4096) : digit (target d p j x) n ≤ 511 := by
    rw [target,masked u]; omega
  have q (n : ℕ) (u : n < 4096) :
      digit (source d p i x + target d p j x) n =
        digit (source d p i x) n + digit (target d p j x) n := by
    apply digit_add
    intro k a
    have := s k (by omega)
    have := t k (by omega)
    unfold R; omega
  apply (flag ..).mp at h
  rw [digit_add,q _ (by omega),source_digit d p i hx,
    stripe_spec (by unfold R; omega) (by omega)] at h
  · have := target_digit d p j hx z
    omega
  intro k hk
  rw [q _ (by omega),stripe_spec (by unfold R; omega) (by omega)]
  have := s k (by omega)
  have := t k (by omega)
  unfold R; omega

theorem wins {d : Pages} {r : Rate} (hr : Small r)
    (h : ∀ p i x, x < 1024 → test d r p i x) : Wins d r := by
  intro p i m
  obtain ⟨j,g⟩ := pick (h p i (m%1024) (by omega)) (m/1024)
  have e := check_offer hr (by omega) _ g
  unfold bonus at *
  rw [eligible,Nat.mod_add_div,ones_mod _ (bounds j p).2.1] at e
  exact ⟨j,e⟩

end HP3D.Lower.Menu
