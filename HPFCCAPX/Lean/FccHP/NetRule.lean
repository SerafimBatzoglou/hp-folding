module

public import FccHP.NetReadout

/-! The truth table has three finite indices and a single nonconstant test for the head position. -/
@[expose] public section
namespace FccHP.Net
open Source Flat Series Layout Scan NPComplete.CookLevin
open Format (Data)
variable {D : Source.Device} {S X Y : Type} {C : Context S} {i j n l b k m d t r : ℕ}

variable {K R J N : S → ℕ} (idx : Cell D ≃ Fin d)
variable {x : ∀ s, Pins D (R s)}

def test (p q : Bool) (x : Pins D r) (h y : Cell D) :=
  p && q && decide (localRule D (decide (offset r x.1 = 0)) h y = x.2)

theorem onHead (p : Params C K R) (a : Num C 4 (fun s => (x s).1.val)) :
    Num C 4 (fun s => flag (offset (R s) (x s).1 = 0)) := by
  refine (a.eq p.r).congr ?_
  intro s
  unfold offset
  exact if_congr (by omega) rfl rfl

theorem fixedRule (p : Params C K R) (a : Num C 4 (fun s => (x s).1.val))
    (z : Num C 5 (fun s => (idx (x s).2).val)) (h y : Cell D) (u v : Bool) :
    Num C 7 (fun s => (test u v (x s) h y).toNat) := by
  have g (b : Bool) := Net.table (j := fun s => idx (x s).2)
    (fun i => (u && v && decide (localRule D b h y = idx.symm i)).toNat) z
  refine ((onHead (x := x) p a).choose (g true) (g false)).congr ?_
  intro s
  by_cases e : offset (R s) (x s).1 = 0 <;> simp [test,e]

theorem rule {h y : S → Fin d} (p : Params C K R)
    (a : Num C 4 (fun s => (x s).1.val)) (z : Num C 5 (fun s => (idx (x s).2).val))
    (l : Num C 0 (fun s => (h s).val)) (m : Num C 0 (fun s => (y s).val)) (u v : Bool) :
    Num C 11 (fun s => (test u v (x s) (idx.symm (h s)) (idx.symm (y s))).toNat) :=
  lookup (j := h) (fun i s => (test u v (x s) (idx.symm i) (idx.symm (y s))).toNat) l
    (fun i => lookup (j := y) (fun j s =>
      (test u v (x s) (idx.symm i) (idx.symm j)).toNat) m
      (fun j => fixedRule idx (x := x) p a z (idx.symm i) (idx.symm j) u v))
end FccHP.Net
