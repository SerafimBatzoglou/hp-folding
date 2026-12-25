module
public import TriAPX.TestAll

/-! Binary lengths via ceiling logarithms, including n = 0. A machine
for 2^h suffices to enumerate binary masks and all alphabet words. -/
@[expose] public section
namespace TriAPX.Program
open CubicHP.Machine CubicHP.Machine.Stack CubicHP.Amplify Finset Code

structure ShortLength {U R : Type} (k : U → R) (x : U → Tape) (n : U → ℕ) : Prop where
  length : Count k x n
  masks : Count k x (fun u => 2^n u)

namespace ShortLength
variable {U V R : Type} {k : U → R} {x : U → Tape} {n i : U → ℕ}

theorem pull (h : ShortLength k x n) {f : V → U} {z : V → Tape}
    (src : Fast (fun w => k (f w)) z (fun w => x (f w))) :
    ShortLength (fun w => k (f w)) z (fun w => n (f w)) :=
  ⟨Pins.count_from h.length src,Pins.count_from h.masks src⟩

theorem tiles (h : ShortLength k x n) : Count k x (fun u => q^n u) :=
  (h.masks.pow 256).congr fun u => by rw [q,←pow_mul,←pow_mul,Nat.mul_comm]

theorem stretch (h : ShortLength k x n) (m : ℕ) :
    ShortLength k x (fun u => m*n u) :=
  ⟨(Count.const _ _ m).mul h.length,
   (h.masks.pow m).congr fun u => by rw [←pow_mul,Nat.mul_comm]⟩

theorem adjust (m : ℕ) :
    Nat.clog 2 (if m = 0 then 2 else m+1) = Code.width m := by
  by_cases p : m = 0
  · subst m
    decide +kernel
  rw [ite_eq_right p,Code.width]
  apply le_antisymm ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr Nat.lt_log2_self)
  exact (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr
    (Nat.lt_succ_of_le (Nat.log2_self_le p))

theorem ofCount (a : Count k x n) : ShortLength k x (fun u => Code.width (n u)) := by
  have t := (Check.eq a (.const _ _ 0)).select (.const _ _ 2) a.succ
  have g : ∀ u, 0 < (if n u = 0 then 2 else n u+1) := fun _ => by split <;> omega
  exact ⟨(t.logUp (.const _ _ 2) (fun _ => by decide)).congr fun _ => adjust _,
    (t.cover (.const _ _ 2) (fun _ => by decide) g).congr fun u => by rw [adjust]⟩
end ShortLength

def letterAt {r n : ℕ} (f : Fin n → Fin r) (j : ℕ) :=
  if h : j < n then (f ⟨j,h⟩).val else 0

variable {U V R : Type} {k : U → R} {x : U → Tape} {n i : U → ℕ}

theorem atDigit {r : ℕ} (p : 0 < r) (a : Count k x n) (b : Count k x i)
    {f : ∀ u, Fin (n u) → Fin r} (t : Count k x (fun u => serial (f u))) :
    Count k x (fun u => letterAt (f u) (i u)) := by
  have q₀ := t.quotPower (.const _ _ r) (a.sub b.succ) (fun _ => p)
  apply ((Check.lt b a).select (q₀.modulo (.const _ _ r) (fun _ => p)) (.const _ _ 0)).congr
  intro u
  dsimp only [letterAt]
  split
  · rename_i lt
    exact digit_at (f u) ⟨i u,lt⟩
  rfl

theorem readAt (a : Count k x n) (b : Count k x i)
    {t : ∀ u, Tile (n u)} (c : Count k x (fun u => serial (t u))) :
    Count k x (fun u => (Code.read (t u) (i u)).val) := by
  apply (atDigit (f := t) (by unfold q; exact Nat.pow_pos (by decide)) a b c).congr
  intro u
  dsimp only [letterAt,Code.read]
  split <;> rfl

end TriAPX.Program
