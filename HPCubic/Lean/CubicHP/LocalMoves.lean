module

public import CubicHP.SignedRow

/-! The local actions of SHIFT_DOUBLE. An action consumes its own
reserves. The two-reserve choice always starts with a fresh block. -/
@[expose] public section
namespace CubicHP.Ratio.LocalPlan

inductive Kind where
  | tip | plain | five | seven | longSingle | coupled | boost | unit
  | octet | taper | spare
  deriving DecidableEq, Repr

namespace Kind

def all : List Kind :=
  [.tip,.plain,.five,.seven,.longSingle,.coupled,.boost,.unit,.octet,.taper,.spare]

theorem mem (k : Kind) : k ∈ all := by cases k <;> decide

def kept : Kind → ℕ
  | .spare => 3
  | _ => 2

theorem bounds (k : Kind) : 2 ≤ k.kept ∧ k.kept ≤ 3 := by cases k <;> decide

/-- Doubled credits after the double conflict fee, before omission costs. -/
def gross (h : ℕ) : Kind → ℕ
  | .tip => 4*h
  | .plain => 4*h-2
  | .five => 10
  | .seven => 14
  | .longSingle | .coupled => 4*h+2
  | .boost | .unit => 4*h+4
  | .octet => 16
  | .taper => 6*h-32
  | .spare => 6*h-16

def timed (r : Row) (j : ℕ) :=
  let a := r.y j
  let b := r.y (j+1)
  let c := r.y (j+2)
  (7 ≤ a ∧ 7 ≤ c) ∨ (4 ≤ a ∧ 6 ≤ b ∧ 6 ≤ c) ∨ (6 ≤ a ∧ 6 ≤ b ∧ 4 ≤ c) ∨
    (a = 3 ∧ ¬r.direct j ∧ 6 ≤ b ∧ 6 ≤ c) ∨
    (j+3 < r.len ∧ c = 3 ∧ ¬r.direct (j+2) ∧ 6 ≤ a ∧ 6 ≤ b)

/-- j is the actual branch start, d its phase, q the number omitted
after it. The supply tests start at the last selected primary site. -/
def fits (r : Row) (j d q h : ℕ) : Kind → Prop
  | .tip => (d = 2 ∨ h ≤ 4) ∧ r.mass (j+h) + (h+2) ≤ r.mass (j+1+q)
  | .plain => (d = 2 ∨ h ≤ 4) ∧ r.mass (j+h) + (h+1) ≤ r.mass (j+1+q)
  | .five => h = 2 ∧ q ≤ 3 ∧ r.mass (j+2) + 5 ≤ r.mass (j+1+q)
  | .seven => h = 3 ∧ q ≤ 4 ∧ r.mass (j+3) + 6 ≤ r.mass (j+1+q)
  | .longSingle => d = 2 ∧ 4 ≤ h ∧ h ≤ 28 ∧ q ≤ 37 ∧
      r.mass (j+h) + (h+3) ≤ r.mass (j+1+q)
  | .coupled => h = q ∧ q ≤ 3 ∧ 3 ≤ r.y j ∧ q+2 ≤ r.y (j+q)
  | .boost => h = q ∧ q ≤ 3 ∧ (4 ≤ r.y j ∨ (r.y j = 3 ∧ ¬r.direct j)) ∧ q+3 ≤ r.y (j+q)
  | .unit => h = q ∧ q ≤ 3 ∧ r.y j = 3 ∧ r.direct j ∧ q+3 ≤ r.y (j+q)
  | .octet => h = 2 ∧ q = 2 ∧ timed r j
  | .taper | .spare => d = 2 ∧ h+2 ≤ q ∧
      r.mass (j+(h+2)) + (h+4) ≤ r.mass (j+1+q)

instance (r : Row) (j : ℕ) : Decidable (timed r j) := by
  unfold timed
  dsimp only
  infer_instance

instance (r : Row) (j d q h : ℕ) (k : Kind) : Decidable (fits r j d q h k) := by
  cases k <;> unfold fits <;> infer_instance

end Kind

inductive Action where
  | ordinary
  | branch (k : Kind) (q h : ℕ)
  deriving DecidableEq, Repr

def directPay (r : Row) (i : ℕ) := if r.direct i then 2 else 0

namespace Action

def kept : Action → ℕ
  | .ordinary => 1
  | .branch k _ _ => k.kept

def width : Action → ℕ
  | .ordinary => 1
  | .branch k q _ => k.kept + q

def gain (r : Row) (i : ℕ) : Action → ℕ
  | .ordinary => directPay r i
  | .branch k q h =>
      directPay r i + (if k = .spare then directPay r (i+1) else 0) + (k.gross h - 3*q)

def Legal (r : Row) (i s : ℕ) : Action → Prop
  | .ordinary => True
  | .branch k q h =>
      let j := i + (k.kept-1)
      let d := (s + (k.kept-1)) % 4
      0 < h ∧ h ≤ q ∧ 0 < r.y (j+q) ∧ 3*q < k.gross h ∧ k.fits r j d q h

instance (r : Row) (i s : ℕ) (x : Action) : Decidable (Legal r i s x) := by
  cases x <;> unfold Legal <;> simp only <;> infer_instance

theorem size (x : Action) :
    1 ≤ x.kept ∧ x.kept ≤ x.width ∧ (x.kept = 1 → x.width = 1) := by
  cases x with
  | ordinary => decide
  | branch k q h =>
    have := k.bounds
    simp only [kept,width]
    omega

theorem zero {r : Row} {i s : ℕ} {x : Action} (a : Legal r i s x)
    (z : gain r i x = 0) : x = .ordinary := by
  cases x with
  | ordinary => rfl
  | branch k q h =>
    have := a.2.2.2.1
    simp only [gain] at z
    omega

/-- Enumerate all strengths and endpoints. The best legal schedule
can choose any of the tied witnesses, with ties first broken by size. -/
def menu (n : ℕ) : List Action :=
  .ordinary :: Kind.all.flatMap fun k =>
    (List.range (n+1)).flatMap fun q =>
      (List.range (n+1)).map fun h => .branch k q h

theorem in_menu {r : Row} {i s n : ℕ} {x : Action} (a : Legal r i s x)
    (b : x.width ≤ n) : x ∈ menu n := by
  cases x with
  | ordinary => simp [menu]
  | branch k q h =>
    have := a.2.1
    simp only [width] at b
    exact List.mem_cons.mpr (Or.inr (List.mem_flatMap.mpr ⟨k,k.mem,
      List.mem_flatMap.mpr ⟨q,List.mem_range.mpr (by omega),
        List.mem_map.mpr ⟨h,List.mem_range.mpr (by omega),rfl⟩⟩⟩))

end Action
end CubicHP.Ratio.LocalPlan
