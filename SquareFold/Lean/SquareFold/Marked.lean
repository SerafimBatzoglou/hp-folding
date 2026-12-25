module

public import SquareFold.Arc
public import SquareFold.Plan

/-! Partial unit assignments. An uninspected gap is neither guaranteed
short nor guaranteed long. An arc skipping a rank is always long. -/
@[expose] public section
namespace SquareFold.Circle.Partial
open Rung
variable {n : ℕ} {i k : Fin n} {g : Fin n → ℕ}

structure Info (n : ℕ) where
  unit : List (Fin n)
  long : List (Fin n)

def Info.fits (s : Info n) (g : Fin n → ℕ) :=
  (∀ i ∈ s.unit, g i = 1) ∧ (∀ i ∈ s.long, g i ≠ 1)

def Info.far (s : Info n) (i k : Fin n) : Bool := decide (next i ≠ k ∨ i ∈ s.long)
def Info.near (s : Info n) (i k : Fin n) : Bool := decide (next i = k ∧ i ∈ s.unit)
def Info.credit (s : Info n) (i k : Fin n) : ℕ := if s.far i k then 1 else 0

variable {s : Info n}

theorem forced_long (p : ∀ i, 0 < g i) (t : s.fits g) (h : 0 < dist g i k)
    (b : s.far i k) : 1 < dist g i k := by
  by_contra bad
  obtain ⟨eq,gu⟩ := adjacent_rank p (show dist g i k = 1 by omega)
  rcases of_decide_eq_true b with ne|l
  · exact ne eq
  exact t.2 i l gu

theorem credit_le (p : ∀ i, 0 < g i) (t : s.fits g) (h : 0 < dist g i k) :
    s.credit i k ≤ Layer.point (dist g i k) := by
  unfold Info.credit
  split
  · rw [Layer.point,ite_eq_left (forced_long p t h ‹_›)]
  exact Nat.zero_le _

theorem forced_short (t : s.fits g) (h : 0 < dist g i k) (b : s.near i k) :
    dist g i k = 1 := by
  obtain ⟨e,w⟩ := of_decide_eq_true b
  have q := t.1 _ w
  have ne : i ≠ k := by intro eq; rw [eq,dist_self] at h; omega
  have step : pre g (i.val+1) = pre g i.val+1 := by
    rw [pre,dite_eq_left i.isLt]
    change pre g i.val+(g i:ℤ) = _
    omega
  have u := congrArg Fin.val e
  simp only [next] at u
  unfold dist
  split at u
  · rw [ite_eq_left (by omega),← u,step]
    omega
  · rw [show i.val+1=n by omega] at step
    rw [ite_eq_right (by omega),← u,pre.eq_1,step]
    omega

inductive Mode where
  | link | low | swap | slide
deriving Repr

structure Step (n : ℕ) where
  mode : Mode
  x : Fin n
  y : Fin n
deriving Repr

def Step.move (w : Step n) : Move n :=
  ⟨match w.mode with
    | .link => .link
    | .low => .low
    | .swap => .swap
    | .slide => .right,
   w.x,w.y,w.x,w.y⟩

def Free (f : Bool) (r : Mask) := f = true → r.rays.left ∧ r.rays.right

def exits (s : Info n) (i k : Fin n) (free : Bool) (w : Step n) : Bool :=
  match w.mode with
  | .link => free
  | .low => true
  | .swap => s.near i w.x && s.near w.y k
  | .slide => false

def extra (s : Info n) (i k : Fin n) (w : Step n) : ℕ :=
  match w.mode with
  | .link | .low => 0
  | .swap => s.credit i w.x + s.credit w.y k
  | .slide => 1

def passes (s : Info n) (c : Fin n → Bool) (a i k : Fin n) (f : Bool) (w : Step n) : Bool :=
  decide (turn a i < turn a w.x ∧ turn a w.x < turn a w.y ∧ turn a w.y < turn a k ∧
    c i ≠ c k ∧ c w.x ≠ c w.y) &&
  match w.mode with
  | .link => c i == c w.x
  | .low => (c i != c w.x) && s.far i w.x && s.far w.y k
  | .swap => (c i != c w.x) && (f || (s.near i w.x && s.near w.y k))
  | .slide => (c i == c w.x) && f

end SquareFold.Circle.Partial
