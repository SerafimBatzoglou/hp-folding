module

public import CubicHP.StackTake

/-! First enabled length in the presence of arbitrary conflicting or absent flags. -/
@[expose] public section
namespace CubicHP.Machine.Stack

open Clause

def firstIndex (s : Tape) := if 0 < offsetFound s then s.length - offsetFound s else 0

theorem chosen {n : ℕ} (b : Assignment (n+1)) :
    firstIndex (binary (List.ofFn b)) = (Alphabet.symbol b).val := by
  have hit (i : ℕ) (lt : i < n+1) :
      (binary (List.ofFn b))[i]?.getD false = true ↔ b ⟨i,lt⟩ = 1 := by
    simp only [binary,List.getElem?_map,List.getElem?_ofFn,dite_eq_left lt,
      Option.map_some,Option.getD_some]
    exact (show ∀ z : Bit, finTwoEquiv z = true ↔ z = 1 by decide) _
  unfold Alphabet.symbol firstIndex offsetFound
  simp only [binary_length,List.length_ofFn]
  cases e : (List.finRange (n+1)).find? (fun i => decide (b i = 1)) with
  | none =>
    rw [show Nat.findGreatest (fun j => (binary (List.ofFn b))[n+1-j]?.getD false = true)
        (n+1) = 0 by
      refine Nat.findGreatest_eq_iff.mpr ⟨by omega,fun h => False.elim (h rfl),?_⟩
      intro j pos _ t
      have no := List.find?_eq_none.mp e ⟨n+1-j,by omega⟩ (List.mem_finRange _)
      exact no (decide_eq_true ((hit _ (by omega)).mp t))]
    rfl
  | some i =>
    obtain ⟨good,j,_,eq,prev⟩ := List.find?_eq_some_iff_getElem.mp e
    have pos : j = i.val := by simpa using congrArg Fin.val eq
    rw [show Nat.findGreatest (fun u => (binary (List.ofFn b))[n+1-u]?.getD false = true)
        (n+1) = n+1-i.val by
      refine Nat.findGreatest_eq_iff.mpr ⟨by omega,fun _ => ?_,?_⟩
      · rw [Nat.sub_sub_self i.isLt.le]
        exact (hit i.val i.isLt).mpr (of_decide_eq_true good)
      · intro u gt le t
        have a := prev (n+1-u) (by omega)
        have v := (hit _ (by omega)).mp t
        simp only [List.getElem_finRange,Fin.cast_mk,Bool.not_eq_true',
          decide_eq_false_iff_not] at a
        exact a v]
    rw [ite_eq_left (by omega)]
    simp; omega

variable {U R : Type} {k : U → R} {x y : U → Tape}

theorem Fast.firstIndex (h : Fast k x y) :
    Count k x (fun u => Stack.firstIndex (y u)) :=
  Pins.select h.offsetFound.pos ((Count.len h).sub h.offsetFound) (.const k x 0)

end CubicHP.Machine.Stack
