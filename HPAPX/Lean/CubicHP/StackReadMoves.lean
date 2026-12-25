module

public import CubicHP.StackAllIndices

/-! Check the length and the legal direction alphabet, with zero padding for out-of-range bit reads. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Walks

variable {U R : Type} {k : U → R} {x : U → Tape}

open Direction Clause BinarySource
variable {y : U → Candidate} {i n : U → ℕ}

theorem length (a : Fast k x (fun u => binary (y u))) :
    Count k x (fun u => (y u).length) := (Count.len a).congr fun _ => binary_length _

theorem readBit (a : Fast k x (fun u => binary (y u))) (b : Count k x i) :
    Selects k x (fun u => digit (y u) (i u)) := by
  have t : Fast k x (fun u => [finTwoEquiv (digit (y u) (i u))]) := by
    apply ((a.discard b).inspect (fun o => o.getD false)).congr
    intro u
    simp only [binary,List.head?_drop,List.getElem?_map,digit]
    cases (y u)[i u]? <;> rfl
  simpa only [Equiv.symm_apply_apply] using (Selects.bit t).map finTwoEquiv.symm

theorem direction (a : Fast k x (fun u => binary (y u))) (b : Count k x i) :
    Selects k x (fun u => stepAt (y u) (i u)) := by
  have c := (Count.const k x 3).mul b
  exact ((readBit a c).pair ((readBit a c.succ).pair (readBit a c.succ.succ))).map
    fun p => axis p.1 p.2.1 p.2.2

theorem legal (a : Fast k x (fun u => binary (y u))) (b : Count k x n) :
    Fast k x (fun u => [decide (correct (y u) (n u))]) := by
  have h : Fast k x (fun u => [decide (∀ j : Fin (n u), (stepAt (y u) j.val).isSome = true)]) := by
    apply Fast.allFin b (fun u j => (stepAt (y u) j.val).isSome = true)
    intro W f z j src idx
    exact (direction (y := fun w => y (f w)) (src.trans (a.pull f)) idx).truth
      fun p => decide (p.isSome = true)
  apply (((length a).eq ((Count.const k x 3).mul b)).andBits h).congr
  intro u
  simp [correct]

end CubicHP.Machine.Stack.Walks
