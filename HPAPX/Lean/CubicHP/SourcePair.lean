module

public import CubicHP.WireOutput

/-! Source feasibility and score machines with inputs specialized to every candidate partial input. -/
@[expose] public section
namespace CubicHP.Machine

open NPComplete.CookLevin BinarySource Sim Wires Clause

/-- The two source machines with fixed finite enumerations of their supported states. -/
structure Hardware (T : Task) where
  test : TM0ComputableInPolyTime T.pair Computability.encodeBool
    (fun q => T.feasible q.1.val q.2)
  score : TM0ComputableInPolyTime (fun q : T.Feasible => T.pair q.val) Computability.encodeNat
    (fun q => T.value q.val.1.val q.val.2)
  first : Enumeration test.toTM0ComputableAux
  second : Enumeration score.toTM0ComputableAux

variable {T : Task}

theorem hardware (A : T.Approximation) : Nonempty (Hardware T) := by
  obtain ⟨a⟩ := A.test
  obtain ⟨b⟩ := A.score
  have finite (M : Computer) : Nonempty (Enumeration M) :=
    ⟨⟨Finset.univ.toList,fun q => Finset.mem_toList.mpr (Finset.mem_univ q)⟩⟩
  obtain ⟨f⟩ := finite a.toTM0ComputableAux
  obtain ⟨g⟩ := finite b.toTM0ComputableAux
  exact ⟨⟨a,b,f,g⟩⟩

variable {n : ℕ}

def payload (z : Assignment (bits n)) := List.ofFn (fun i : Fin n => z (finSumFinEquiv (.inl i)))
def shorter (z : Assignment (bits n)) (j : Fin (n+1)) := (payload z).take j.val
def tape (s : List Bool) (j : Fin (n+1)) : Pattern (bits n) :=
  (pairBits s []).map Sum.inl ++
    ((List.ofFn (fun i : Fin n => Sum.inr (finSumFinEquiv (.inl i)) : Fin n → Source (bits n))).take j.val)

theorem on_tape (s : List Bool) (z : Assignment (bits n)) (j : Fin (n+1)) :
    fill (tape s j) z = pairBits s (binary (shorter z j)) := by
  simp [Sim.fill,tape,bit,pairBits,binary,shorter,payload,List.map_take,List.map_ofFn,Function.comp_def]
  rfl

theorem fits (x : T.Input) (z : Assignment (bits n)) (j : Fin (n+1)) :
    (T.pair (x,shorter z j)).length ≤ 2*x.val.length+1+n := by
  simp only [Task.pair,pairBits_length,Task.enc,binary_length,shorter,payload,List.length_take,
    List.length_ofFn]
  omega

theorem allow {M : Computer} {i o : List Symbol} {k l : ℕ}
    (h : MachineOutputsInTime M.M i o k) (le : k ≤ l) :
    MachineOutputsInTime M.M i o l := by
  obtain ⟨q,t,a,b,c⟩ := h
  exact ⟨q,t,a.trans le,b,c⟩

end CubicHP.Machine
