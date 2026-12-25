module

public import FccHP.NetChoice

/-! Hardwire any fixed finite lookup table. A left-associated sum adds one register independent of the number of entries. -/
@[expose] public section
namespace FccHP.Net
open Source Flat Series Layout Scan NPComplete.CookLevin
open Format (Data)
variable {D : Source.Device} {S X Y : Type} {C : Context S} {i j n l b k m d t r : ℕ}

theorem sum (f : Fin d → S → ℕ) (p : ∀ i, Num C b (f i)) :
    Num C (b+1) (fun s => ∑ i, f i s) := by
  induction d with
  | zero => simpa using (const C 0).widen (Nat.zero_le (b+1))
  | succ d ih =>
    have a := ih (fun i => f i.castSucc) (fun _ => p _)
    apply ((a.add (p (Fin.last d))).widen (by omega : _ ≤ b+1)).congr
    intro s
    rw [Fin.sum_univ_castSucc]

theorem lookup {j : S → Fin d} (f : Fin d → S → ℕ)
    (p : Num C b (fun s => (j s).val)) (q : ∀ i, Num C l (f i)) :
    Num C (max b (l+1)+1) (fun s => f (j s) s) := by
  have h (i : Fin d) := (p.eq (const C i.val)).mul (q i)
  refine (sum (fun i s => flag ((j s).val = i.val)*f i s) h).widen ?_ |>.congr ?_
  · omega
  intro s
  simp [flag,Fin.val_inj]

theorem table {j : S → Fin d} (f : Fin d → ℕ)
    (p : Num C b (fun s => (j s).val)) :
    Num C (max b 1+1) (fun s => f (j s)) :=
  lookup (fun i _ => f i) p (fun _ => const _ _)

end FccHP.Net
