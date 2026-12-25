module

public import SquareFold.RankSearch

/-! Interval optimization. Every entry retains a valid witness. Prefer
a nonempty witness in case of a tie with stopping so the exterior cap
can be collected even when the last rung itself has a unit cap. -/
@[expose] public section
namespace SquareFold.Circle.Search
variable {n : ℕ} {X : Fin n → ℤ} {i j : Fin n} {r : Mask}

structure Reply (X : Fin n → ℤ) (i j : Fin n) (r : Mask) where
  path : List (Move n)
  ok : check X i j r path = true

def stop (X : Fin n → ℤ) (i j : Fin n) (r : Mask) : Reply X i j r := ⟨[],rfl⟩

def merit (X : Fin n → ℤ) (i j : Fin n) (p : List (Move n)) :=
  if p.isEmpty then 0 else price X i j p + 1

def Reply.score (b : Reply X i j r) := merit X i j b.path

theorem weak {p q : List (Move n)} (le : merit X i j p ≤ merit X i j q) :
    price X i j p ≤ price X i j q := by
  cases p <;> cases q <;> simp only [merit,List.isEmpty_cons,List.isEmpty_nil,
    Bool.false_eq_true,↓reduceIte,price] at * <;> omega

abbrev Table (X : Fin n → ℤ) := (i j : Fin n) → (r : Mask) → Reply X i j r

def attempt (t : Table X) (i j : Fin n) (r : Mask) (m : Move n) : Reply X i j r :=
  if h : Test X i j r m then
    let b := t m.x m.y (after X i j r m)
    ⟨m :: b.path,by rw [check,Bool.and_eq_true,decide_eq_true_eq]; exact ⟨h,b.ok⟩⟩
  else stop X i j r

def update (t : Table X) : Table X := fun i j r =>
  moves X i j Reply.score (stop X i j r) (attempt t i j r)

def Wins (t : Table X) (k : ℕ) :=
  ∀ (i j : Fin n) (r : Mask) (p : List (Move n)), p.length ≤ k →
    check X i j r p = true → merit X i j p ≤ (t i j r).score

theorem zero (X : Fin n → ℤ) : Wins (stop X) 0 := by
  intro i j r p len _
  have e : p = [] := by simpa using len
  subst p
  exact le_rfl

theorem improve {k : ℕ} {t : Table X} (w : Wins t k) : Wins (update t) (k+1) := by
  intro i j r p len ok
  cases p with
  | nil => exact Nat.zero_le _
  | cons m ms =>
    rw [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    have l := weak (w m.x m.y (after X i j r m) ms (by simpa using len) ok.2)
    apply le_trans _ (at_move X i j Reply.score (stop X i j r) (attempt t i j r) m ok.1)
    simp only [Reply.score,attempt,dite_eq_left ok.1,merit,List.isEmpty_cons,
      Bool.false_eq_true,↓reduceIte,price]
    omega

end SquareFold.Circle.Search
