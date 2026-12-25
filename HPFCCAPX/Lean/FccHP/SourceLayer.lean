module

public import FccHP.SourceBatch

/-! Number the new pins explicitly. Equal cost bounds on each formula give a linear layer cost. -/
@[expose] public section
namespace FccHP.Source
open Turing TM0 NPComplete.CookLevin
open Format (Data)
variable {u a : Data} {m n t k : ℕ} {X Y : Type}

open Verifier Protect

namespace Bus

def layer (p : Bus t X) (index : Y ≃ Fin n) (f : Y → Form X) : Bus t Y :=
  let g := grow p.bank p.pin n (f ∘ index.symm)
  ⟨g.next,g.atWire ∘ index⟩

theorem layer_eq (p : Bus t X) (index : Y ≃ Fin n) (f : Y → Form X) (w : Bits t) (y : Y) :
    (p.layer index f).read w y = (f y).value (p.read w) := by
  unfold layer read
  simp only [Function.comp_apply,grow_read,index.symm_apply_apply]

theorem layer_bound (p : Bus t X) (index : Y ≃ Fin n) (f : Y → Form X)
    (h : ∀ y, (f y).cost ≤ k) :
    (p.layer index f).bank.n ≤ p.bank.n + n*k := by
  unfold layer
  rw [grow_size]
  apply Nat.add_le_add_left
  simpa using Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => h (index.symm i))

def start (h : 0 < t) : Bus t (Fin t) :=
  ⟨⟨0,⟨Fin.elim0,Fin.elim0,Fin.elim0,.inl ⟨0,h⟩,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩⟩,Sum.inl⟩

theorem start_read (h : 0 < t) (w : Bits t) : (start h).read w = w := rfl

end Bus

end FccHP.Source
