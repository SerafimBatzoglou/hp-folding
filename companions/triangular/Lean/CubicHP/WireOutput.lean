module

public import CubicHP.WireThreshold

/-! Observe a padded binary digit of an actual machine output, with a uniform gate bound. -/
@[expose] public section
namespace CubicHP.Sim.Enumeration

open Wires Turing NPComplete.CookLevin Clause
variable {M : Computer} (E : Enumeration M) {m : ℕ} (start : Fin m) (p : Pattern m)

def atIndex (w i : ℕ) : Cell w := ⟨w + min w i,by omega⟩

def outputBit (t w i : ℕ) : Device (Fin m) :=
  E.device start p (.inr (atIndex w i,some true)) t

theorem bit_at {t w i : ℕ} (lt : i < w) (z : Assignment m) {y : List Bool}
    (h : MachineOutputsInTime M.M (tapeSymbols (fill p z)) (tapeSymbols y) t) :
    (E.outputBit start p t w i).run z = digit y i := by
  have a := ((E.outputBit start p t w i).spec id z).1
  rw [Function.comp_id] at a
  rw [← a]
  apply Bool.eq_iff_iff.mpr
  refine (E.observes start p (atIndex w i) (some true) z h).trans ?_
  have eq : offset (atIndex w i) = (i:ℤ) := by
    simp [offset,atIndex,min_eq_right lt.le]
  rw [eq,Tape.mk₁,Tape.mk₂,Tape.mk'_nth_nat,ListBlank.nth_mk,List.getI_eq_getElem?_getD]
  simp only [digit,tapeSymbols,List.getElem?_map]
  cases e : y[i]? with
  | none => decide
  | some b => cases b <;> decide

theorem bit_cost (t w i : ℕ) : (E.outputBit start p t w i).cost ≤ (t+1)*E.layerCost (w+t) := by
  rw [← ((E.outputBit start p t w i).spec id (fun _ => 0)).2]
  exact E.gates start p (.inr (atIndex w i,some true)) t

def yes (t : ℕ) := E.device start p (.inr (head 0,some true)) t

theorem boolean {t : ℕ} (z : Assignment m) {y : Bool}
    (h : MachineOutputsInTime M.M (tapeSymbols (fill p z))
      (tapeSymbols (Computability.encodeBool y)) t) : (E.yes start p t).run z = y := by
  have a := ((E.yes start p t).spec id z).1
  rw [Function.comp_id] at a
  rw [← a]
  exact E.decides start p z h

theorem yes_cost (t : ℕ) : (E.yes start p t).cost ≤ (t+1)*E.layerCost (0+t) := by
  rw [← ((E.yes start p t).spec id (fun _ => 0)).2]
  exact E.gates start p (.inr (head 0,some true)) t

end CubicHP.Sim.Enumeration
