module

public import FccHP.NetFinish

/-! A uniform disjunction serializer from a serializer for one indexed alternative. Both cardinality and start can vary. -/
@[expose] public section
namespace FccHP.Net
open Source Flat Series Layout Scan NPComplete.CookLevin
open Format (Data)
variable {D : Source.Device} {S X Y : Type} {C : Context S} {i j n l b k m d t r : ℕ}

variable {t n k m : S → ℕ} {U V : S → Type}

theorem choices (idx : ∀ s, V s ≃ Fin (m s)) (f : ∀ s, V s → Form (U s))
    (v : ∀ s, U s → ℕ) (eq : ∀ s y, (f s y).cost = k s) (p : ∀ s, 0 < k s)
    (pt : Num C b t) (pn : Num C b n) (pk : Num C b k) (pm : Num C b m)
    (lo : 1 ≤ b) (hi : b+4 < 50)
    (body : Columns (C.child m) l d (fun x =>
       block (t x.1) (v x.1) (n x.1+x.2.val*k x.1) (f x.1 ((idx x.1).symm x.2))))
    (hl : l+2 < 50) :
    Columns C (max (max b l+2) (b+6)) (max (max b (max d 52)+2) 57)
      (fun s => block (t s) (v s) (n s) (Form.someOf (idx s) (f s))) := by
  have a := Columns.each pm body hl
  have z := finish_cols pt pn pk pm lo hi
  refine (a.append z (by omega)).congr ?_
  intro s
  rw [alternatives (idx s) (f s) _ _ _ (eq s) (p s)]
  rfl

end FccHP.Net
