module
public import TriAPX.BankSlots

/-! Classify every consecutive pair of visits except G and L. A cut
is numbered by the visit that follows it. This includes the k=1 case. -/
@[expose] public section
namespace TriAPX.Slots
variable {k i : ℕ}

structure Short (k i : ℕ) : Prop where
  pos : 0 < i
  lt : i < 8*k
  G : i ≠ 6*k
  L : i ≠ 7*k

def start (k i : ℕ) := arm k (i-1) true
def finish (k i : ℕ) := arm k i false
def lo (k i : ℕ) := min (start k i) (finish k i)
def hi (k i : ℕ) := max (start k i) (finish k i)

theorem openings (h : 0 < k) :
    arm k 0 false = 0 ∧ arm k (8*k-1) true = 16*k-1 ∧
    start k (6*k) = 14*k-1 ∧ finish k (6*k) = 4*k ∧
    start k (7*k) = 3 ∧ finish k (7*k) = 14*k := by
  have e := (groupC h).first
  have f := (groupA h).fourth
  have g := (groupD h).fourth
  have p := (groupB (i := k-1) (by omega : k-1 < k)).third
  have u := (groupB h).fourth
  have v := (groupA (i := k-1) (by omega : k-1 < k)).third
  unfold start finish
  rw [show 7*k-1-(k-1)=6*k by omega] at p
  rw [show 8*k-1-(k-1)=7*k by omega] at v
  simp only [ite_true,Nat.sub_zero] at e f g u
  exact ⟨e,by omega,by omega,by omega,by omega,by omega⟩

def shape (k a b : ℕ) :=
  b = a+1 ∨
  (b = a+3 ∧ ((a%4 = 0 ∧ 4 ≤ a ∧ b < 4*k) ∨
               (a%4 = 2 ∧ 4*k+2 ≤ a ∧ b < 8*k-2))) ∨
  (a = 8*k-2 ∧ b = 12*k-1) ∨ (a = 4*k+1 ∧ b = 12*k)

theorem Short.kind (h : Short k i) : shape k (lo k i) (hi k i) := by
  obtain ⟨p,t,g,l⟩ := h
  have a : 0 < k := by omega
  unfold lo hi start finish
  rcases lt_trichotomy i k with m|m|m
  · left
    rw [(groupC (i := i-1) (by omega : i-1 < k)).second,(groupC m).first,ite_eq_right (by omega)]
    omega
  · subst i
    left
    have y := (groupA a).first
    rw [Nat.add_zero] at y
    rw [(groupC (i := k-1) (by omega : k-1 < k)).second,y]
    omega
  rcases lt_trichotomy i (2*k) with n|n|n
  · have x := (groupA (i := i-1-k) (by omega : i-1-k < k)).second
    have y := (groupA (i := i-k) (by omega : i-k < k)).first
    rw [show k+(i-1-k)=i-1 by omega] at x
    rw [show k+(i-k)=i by omega] at y
    rw [x,y]
    left
    omega
  · subst i
    have x := (groupA (i := k-1) (by omega : k-1 < k)).second
    rw [show k+(k-1)=2*k-1 by omega] at x
    have y := (groupD a).first
    rw [Nat.add_zero] at y
    rw [x,y]
    left
    omega
  rcases lt_trichotomy i (3*k) with q|q|q
  · have x := (groupD (i := i-1-2*k) (by omega : i-1-2*k < k)).second
    have y := (groupD (i := i-2*k) (by omega : i-2*k < k)).first
    rw [show 2*k+(i-1-2*k)=i-1 by omega] at x
    rw [show 2*k+(i-2*k)=i by omega] at y
    rw [x,y]
    left
    omega
  · subst i
    have x := (groupD (i := k-1) (by omega : k-1 < k)).second
    have y := (groupC (i := k-1) (by omega : k-1 < k)).third
    rw [show 2*k+(k-1)=3*k-1 by omega] at x
    rw [show 4*k-1-(k-1)=3*k by omega] at y
    rw [x,y]
    right; right; left
    omega
  rcases lt_trichotomy i (4*k) with r|r|r
  · have x := (groupC (i := 4*k-i) (by omega : 4*k-i < k)).fourth
    have y := (groupC (i := 4*k-1-i) (by omega : 4*k-1-i < k)).third
    rw [show 4*k-1-(4*k-i)=i-1 by omega,ite_eq_right (by omega)] at x
    rw [show 4*k-1-(4*k-1-i)=i by omega] at y
    rw [x,y]
    right; left
    omega
  · subst i
    have x := (groupC a).fourth
    have y := (groupB a).first
    rw [Nat.sub_zero] at x
    rw [Nat.add_zero] at y
    rw [x,y]
    left
    simp
  rcases lt_trichotomy i (5*k) with s|s|s
  · have x := (groupB (i := i-1-4*k) (by omega : i-1-4*k < k)).second
    have y := (groupB (i := i-4*k) (by omega : i-4*k < k)).first
    rw [show 4*k+(i-1-4*k)=i-1 by omega] at x
    rw [show 4*k+(i-4*k)=i by omega] at y
    rw [x,y]
    left
    omega
  · subst i
    have x := (groupB (i := k-1) (by omega : k-1 < k)).second
    have y := (groupD (i := k-1) (by omega : k-1 < k)).third
    rw [show 4*k+(k-1)=5*k-1 by omega] at x
    rw [show 6*k-1-(k-1)=5*k by omega] at y
    rw [x,y]
    right; right; right
    omega
  by_cases u : i < 6*k
  · have x := (groupD (i := 6*k-i) (by omega : 6*k-i < k)).fourth
    have y := (groupD (i := 6*k-1-i) (by omega : 6*k-1-i < k)).third
    rw [show 6*k-1-(6*k-i)=i-1 by omega] at x
    rw [show 6*k-1-(6*k-1-i)=i by omega] at y
    rw [x,y]
    left
    omega
  by_cases v : i < 7*k
  · have x := (groupB (i := 7*k-i) (by omega : 7*k-i < k)).fourth
    have y := (groupB (i := 7*k-1-i) (by omega : 7*k-1-i < k)).third
    rw [show 7*k-1-(7*k-i)=i-1 by omega] at x
    rw [show 7*k-1-(7*k-1-i)=i by omega] at y
    rw [x,y]
    right; left
    omega
  have x := (groupA (i := 8*k-i) (by omega : 8*k-i < k)).fourth
  have y := (groupA (i := 8*k-1-i) (by omega : 8*k-1-i < k)).third
  rw [show 8*k-1-(8*k-i)=i-1 by omega] at x
  rw [show 8*k-1-(8*k-1-i)=i by omega] at y
  rw [x,y]
  left
  omega

end TriAPX.Slots
