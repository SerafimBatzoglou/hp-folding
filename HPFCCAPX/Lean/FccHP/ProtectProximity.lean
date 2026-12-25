module

public import FccHP.ProtectVerify
public import FccHP.TestSymbolFamily

/-! Quantitative interface to the prospective assignment tester.
This module proves recovery from proximity. Construction of such tests
for an arbitrary circuit is a separate obligation. -/
@[expose] public section
namespace FccHP.Protect
open Test.Symbols
variable {t n m w d L : ℕ} {X : Fin n → Type} {T : Checks X m w}
  {a : ∀ x, X x} {accept : Bits t → Bool}

structure Inputs {n : ℕ} (X : Fin n → Type) (t : ℕ) where
  position : Fin (length t) → Fin n
  bit : ∀ j, X (position j) → Bool

def view (p : Inputs X t) (a : ∀ x, X x) : Bits (length t) :=
  fun j => p.bit j (a (p.position j))

def Yes (accept : Bits t → Bool) := ∃ w, accept w = true

structure Tester (T : Checks X m w) (p : Inputs X t) (accept : Bits t → Bool) (L : ℕ) : Prop where
  complete : ∀ c, recognize accept c = true →
    ∃ a, view p a = c ∧ ∀ i, accepted T a i = true
  close : Yes accept → ∀ a,
    ∃ c, recognize accept c = true ∧
      m*hammingDist c (view p a) ≤ L*(violations T a).card*length t

variable {p : Inputs X t}

theorem Tester.solvable (h : Tester T p accept L) (pos : 0 < t) (yes : Yes accept) :
    Solvable T := by
  obtain ⟨x,hx⟩ := yes
  obtain ⟨a,_,ok⟩ := h.complete _ ((recognized pos _ _).mpr ⟨x,hx,rfl⟩)
  exact ⟨a,ok⟩

theorem Tester.recovery (h : Tester T p accept L) (pos : 0 < t) (yes : Yes accept)
    (few : 32*L*(violations T a).card < m) :
    ∃ x, recoverValid accept (view p a) = some x ∧ accept x = true := by
  obtain ⟨c,ok,bound⟩ := h.close yes a
  have e : 32*hammingDist c (view p a) < length t := by
    have k := Nat.mul_le_mul_left 32 bound
    rw [mul_left_comm,← mul_assoc 32,← mul_assoc 32] at k
    exact Nat.lt_of_mul_lt_mul_left (k.trans_lt (Nat.mul_lt_mul_of_pos_right few (length_pos t)))
  obtain ⟨x,u,v,_⟩ := recover_valid pos ok e
  exact ⟨x,u,v⟩

end FccHP.Protect
