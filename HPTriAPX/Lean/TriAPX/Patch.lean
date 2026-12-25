module
public import TriAPX.RoofTime

/-! The roof uses the interleaved order. The lower patch index is
explicit in the word and the circuit runs backwards from it to A-bar. -/
@[expose] public section
namespace TriAPX
open Finset
variable {w : Word} {f : Fold w}

namespace ContactPair
variable (B : ContactPair f)

/-- Circuit time of a backbone position on the reversed second piece. -/
def returnTime (j : Idx w) := B.first+1+(B.b.2.val-j.val)

def onReturn (j : Idx w) := B.a.2.val ≤ j.val ∧ j.val ≤ B.b.2.val

theorem at_return {j : Idx w} (h : B.onReturn j) :
    B.returnTime j < B.circuit.len ∧ B.circuit.p (B.returnTime j) = f.pos j := by
  unfold onReturn at h
  have ne : B.a.2.val ≠ B.b.2.val := fun e => B.distinct (Fin.ext e)
  have hi : B.returnTime j < B.length := by unfold length second returnTime; omega
  have e : B.index (B.returnTime j) = j := by
    rw [Fin.ext_iff,B.other_index (by unfold returnTime; omega) hi,ite_eq_right (by omega)]
    unfold returnTime
    omega
  exact ⟨hi,congrArg f.pos e⟩

/-- The elapsed time before the closing contact is a backwards word difference. -/
theorem to_return {j n : Idx w} (hj : B.onReturn j) (hn : B.a.2 ≤ n) (le : n ≤ j) :
    B.circuit.atTime ((B.returnTime j : ℤ) + (j.val-n.val : ℤ)) = f.pos n := by
  rw [Fin.le_def] at hn le
  have t : B.onReturn n := ⟨hn,le.trans hj.2⟩
  have eq : (B.returnTime j : ℤ) + (j.val-n.val : ℤ) = B.returnTime n := by
    have := hj.2
    unfold returnTime
    omega
  rw [eq,Circuit.at_index _ (B.at_return t).1,(B.at_return t).2]

/-- Elapsed time to a backbone position after jumping across A. -/
def across (j n : Idx w) : ℤ := (j.val : ℤ)-B.a.2.val+1+(n.val-B.a.1.val : ℤ)

theorem to_front {j n : Idx w} (hj : B.onReturn j) (hn : n ∈ Icc B.a.1 B.b.1) :
    B.circuit.atTime ((B.returnTime j : ℤ) + B.across j n) = f.pos n := by
  have a := B.start
  simp only [mem_Icc,Fin.le_def] at hn
  let k := n.val-B.a.1.val
  have le : k ≤ B.first := by unfold k first; omega
  have hi : k < B.circuit.len := by change k < B.length; unfold length; omega
  have e : B.index k = n := by rw [Fin.ext_iff,B.forward_index le]; unfold k; omega
  have eq : (B.returnTime j : ℤ) + B.across j n = (k : ℤ) + B.circuit.len := by
    change _ = (k : ℤ) + B.length
    unfold onReturn at hj
    unfold returnTime across length second k
    omega
  rw [eq,Circuit.period,Circuit.at_index _ hi]
  exact congrArg f.pos e

end ContactPair

namespace Roof
variable {k : ℕ} (U : Roof w k)

theorem lower_patch {P : ContactPair f} (h : (U.unit 2).Captured P)
    {a : Edge w} (link : U.patch.Link f a) : P.onReturn a.2 :=
  ⟨(h.first.second.2.trans_lt (U.left.trans_le link.second.1)).le,
   (link.second.2.trans_lt (U.right.trans_le h.second.second.1)).le⟩

end Roof
end TriAPX
