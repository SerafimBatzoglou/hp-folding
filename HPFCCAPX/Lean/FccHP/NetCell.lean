module

public import FccHP.NetRule

/-! One transition case compares the head label with a neighbor label using two direct wire references. -/
@[expose] public section
namespace FccHP.Net
open Source Flat Series Layout Scan NPComplete.CookLevin
open Format (Data)
variable {D : Source.Device} {S X Y : Type} {C : Context S} {i j n l b k m d t r : ℕ}

variable {K R J N : S → ℕ} (idx : Cell D ≃ Fin d)
variable {x : ∀ s, Pins D (R s)}

def entry (x : Pins D r) (h y : Cell D) : Form (Pins D r) :=
  .bin (fun u v => test u v x h y)
    (.leaf (loc r 0,h)) (.leaf (loc r (offset r x.1+shift D h),y))

theorem transition {h y : S → Fin d} (p : Params C K R) (j : Num C 2 J)
    (a : Num C 4 (fun s => (x s).1.val)) (z : Num C 5 (fun s => (idx (x s).2).val))
    (l : Num C 0 (fun s => (h s).val)) (m : Num C 0 (fun s => (y s).val)) (n : S → ℕ) :
    Columns C 17 53 (fun s =>
      block (K s+1) (numbers idx (C.u s) (K s) (R s) (J s)) (n s)
        (entry (x s) (idx.symm (h s)) (idx.symm (y s)))) := by
  have w := pins idx (x := fun s => (loc (R s) 0,idx.symm (h s))) p j
    (readAt p (const C 0)) (inverse idx (i := h) l)
  have e := pins idx (x := fun s =>
    (loc (R s) (offset (R s) (x s).1+shift D (idx.symm (h s))),idx.symm (y s))) p j
    (near idx (x := fun s => (x s).1) (i := h) p a l) (inverse idx (i := y) m)
  exact gate (op := fun s u v => test u v (x s) (idx.symm (h s)) (idx.symm (y s))) w e
    (fun u v => (rule idx (x := x) (h := h) (y := y) p a z l m u v).widen (by decide))
    (by decide) (by decide)
end FccHP.Net
