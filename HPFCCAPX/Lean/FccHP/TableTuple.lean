module

public import FccHP.TableBundle

/-! Replace a four-bit query by four binary edges over a sixteen-symbol alphabet. -/
@[expose] public section
namespace FccHP.Table
open Expander
variable {V I A : Type}

abbrev Symbol := Fin 4 → Bit

theorem alphabet : Fintype.card Symbol = 16 := by
  rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]
  norm_num

namespace Tuple
variable (q : I → Query V)

def predicate (i : I) (j : Fin 4) (x y : Symbol) : Bit :=
  if (q i).check x = true ∧ x j = y 0 then 1 else 0

def graph : Network (V ⊕ I) (I × Fin 4) Symbol where
  left k := .inr k.1
  right k := .inl ((q k.1).atBit k.2)
  test k t := predicate q k.1 k.2 t.1 t.2

def put (r : V → Bit) : V ⊕ I → Symbol
  | .inl v => fun _ => r v
  | .inr i => r ∘ (q i).atBit

def bit (a : V ⊕ I → Symbol) (v : V) := a (.inl v) 0

theorem put_bit (r : V → Bit) : bit (put q r) = r := rfl

theorem valid (a : V ⊕ I → Symbol) (i : I) (j : Fin 4) :
    (graph q).holds a (i,j) ↔
    (q i).check (a (.inr i)) = true ∧ a (.inr i) j = bit a ((q i).atBit j) := by
  simp [Network.holds,graph,predicate,bit]

theorem perfect (r : V → Bit) (ok : ∀ i, (q i).check (r ∘ (q i).atBit) = true)
    (k : I × Fin 4) : (graph q).holds (put q r) k :=
  (valid q _ _ _).mpr ⟨ok k.1,rfl⟩

theorem readback (a : V ⊕ I → Symbol) (i : I)
    (ok : ∀ j, (graph q).holds a (i,j)) :
    (q i).check (bit a ∘ (q i).atBit) = true := by
  have p (j) := (valid q a i j).mp (ok j)
  have e : bit a ∘ (q i).atBit = a (.inr i) := funext (fun j => (p j).2.symm)
  rw [e]
  exact (p 0).1

theorem loss [Fintype I] (a : V ⊕ I → Symbol) :
    (rejected q (bit a)).card ≤ ((graph q).bad a).card := by
  suffices h : (rejected q (bit a)).card * 1 ≤ 1 * ((graph q).bad a).card by simpa using h
  apply count_product (fun i => (q i).check (bit a ∘ (q i).atBit) ≠ true)
    (fun k => ¬ (graph q).holds a k)
  intro i bad
  have e : ¬ ∀ j, (graph q).holds a (i,j) := fun t => bad (readback q a i t)
  obtain ⟨j,h⟩ := not_forall.mp e
  rw [one_mul]
  exact Finset.card_pos.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩

end Tuple

end FccHP.Table
