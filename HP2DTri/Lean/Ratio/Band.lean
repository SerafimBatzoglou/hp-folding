module
public import Ratio.Rows
public import Ratio.MobileGoal

/-! A layer of the finite certificate. Slots past the number of real
nodes need no score conclusion. All arithmetic uses the uniform width. -/
@[expose] public section
namespace Ratio.Band
open Lanes Pack

def width : ℕ := 4096

theorem outside {k : ℕ} (hk : k < 1024) {n i : ℕ} (h : n ≤ i) :
    get (fill n k) i = 0 := by
  induction n generalizing i with
  | zero =>
    rw [show fill 0 k = 0 by simp [fill,show unit 0 = 0 by rfl]]
    simp [Lanes.get]
  | succ n ih =>
    cases i with
    | zero => omega
    | succ i =>
      rw [show i+1 = 1+i by omega,← get_right,Nat.shiftRight_eq_div_pow]
      have e : fill (n+1) k / 2^(10*1) = fill n k := by
        rw [fill,unit_succ,add_mul,mul_assoc,fill]
        omega
      rw [e,ih (by omega)]

structure Level where
  count : ℕ
  tags : ℕ
  row : Directory

namespace Level

variable (X : Level)

def read (i : ℕ) := if i < 7227 then (X.row i).column else 0
def pos (x : ℕ) := !(Nat.beq (get X.tags x) 0)
def value (x i : ℕ) : Option ℤ :=
  let a := get (X.read i) x
  if a = 0 then none else some ((a : ℤ) - 115)

def good (i : ℕ) := Nat.beq (X.read i) 0 || proper width (X.read i)

structure Valid : Prop where
  small : X.count ≤ width
  uniform : solid width X.tags
  safe : Pack.Valid X.good id 7227

def Bill (w : Flags) := budget w - right w

def Real (w : Flags) (x : ℕ) : Prop :=
  x < X.count ∧ X.pos x = tag w ∧ ∀ i z, X.value x i = some z →
    ∃ s, mobile.Accept i w s ∧ z + Bill w ≤ 3*(s : ℤ)

variable {X}

theorem Valid.correct (h : X.Valid) {i : ℕ} (nz : X.read i ≠ 0) :
    i < 7227 ∧ proper width (X.read i) := by
  have b : i < 7227 := by by_contra g; simp [read,g] at nz
  have a : X.good i := h.safe _ b
  simp only [good,Bool.or_eq_true,Nat.beq_eq,nz,false_or] at a
  exact ⟨b,a⟩

theorem Valid.bounded (h : X.Valid) (i : ℕ) : Bounded width (X.read i) 255 := by
  by_cases e : X.read i = 0
  · rw [e]; exact zero_bound _ _
  exact proper_bound (h.correct e).2

theorem Valid.claim {x i : ℕ} {z : ℤ} (h : X.Valid) (hx : x < X.count)
    (ok : X.value x i = some z) :
    i < 7227 ∧ X.read i ≠ 0 ∧ 98 ≤ get (X.read i) x ∧ z = (get (X.read i) x : ℤ)-115 := by
  simp only [value] at ok
  split at ok
  · contradiction
  next ne =>
    have nz : X.read i ≠ 0 := by intro e; simp [Lanes.get,e] at ne
    obtain ⟨b,p⟩ := h.correct nz
    exact ⟨b,nz,(proper_gap p (hx.trans_le h.small)).resolve_left ne,(Option.some.inj ok).symm⟩

end Level
end Ratio.Band
