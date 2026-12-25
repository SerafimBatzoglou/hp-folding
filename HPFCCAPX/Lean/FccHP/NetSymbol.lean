module

public import FccHP.NetPair

/-! Compile arbitrary unary predicates on the three tape symbols and literal gates. -/
@[expose] public section
namespace FccHP.Net
open Source Flat Series Layout Scan NPComplete.CookLevin
open Format (Data)
variable {D : Source.Device} {S X Y : Type} {C : Context S} {i j n l b k m d t r : ℕ}

variable {K R J N : S → ℕ} (idx : Cell D ≃ Fin d)
variable {f : S → Symbol → Bool}

def Pred (C : Context S) (f : S → Symbol → Bool) :=
  ∀ y, Num C 6 (fun s => (f s y).toNat)

theorem Pred.take (p : Pred C f) (H : S → Prop) :
    Pred (C.take H) (fun s => f s.val) :=
  fun _ => (p _).take H

theorem Pred.bit {b : S → Bool} (p : Pred C f) (a : Num C 12 (fun s => (b s).toNat)) :
    Num C 15 (fun s => (f s (some (b s))).toNat) := by
  have h := (a.eq (const C 1)).choose (p (some true)) (p (some false))
  refine h.congr ?_
  intro s
  cases b s <;> rfl

theorem Pred.input (p : Pred C f) (a : Num C 5 N)
    (h : ∀ s, N s < (pairBits (C.u s) []).length) :
    Num C 15 (fun s => (f s ((pairBits (C.u s) [])[N s]?)).toNat) := by
  refine (p.bit (b := fun s => ((pairBits (C.u s) [])[N s]?).getD false) (pairQuery a)).congr ?_
  intro s
  rw [List.getElem?_eq_getElem (h s)]
  rfl

theorem lit {b : S → Bool} (k : Num C 2 K) (n : Num C 16 N)
    (v : Num C 15 (fun s => (b s).toNat)) :
    Columns C 18 53 (fun s => block (K s+1) Fin.val (N s) (.lit (b s) : Form (Fin (K s+1)))) := by
  have w := ((k.add (const C 1)).widen (by decide : _ ≤ 16)).prev n
  exact gate (op := fun s _ _ => b s) w w (fun _ _ => v.widen (by decide))
    (by decide) (by decide)
end FccHP.Net
