module
public import TriAPX.VariableRead

/-! A variable that never occurs has no dedicated gate. Route its
query to the prescribed first literal of the first nonempty row. -/
@[expose] public section
namespace TriAPX.Program
open CubicHP.Machine CubicHP.Machine.Stack CubicHP.Amplify Patch Finset Formula

def anchorVar (A : Single) (j : Fin A.v) : ↥A.F.live :=
  if h : j ∈ A.F.live then ⟨j,h⟩ else A.F.rootVar ⟨0,A.live⟩ 0

theorem anchorKey (A : Single) (j : Fin A.v) :
    (if j ∈ A.F.live then j.val*(46*A.n+1)+0 else
      A.F.key (A.F.center ⟨0,A.live⟩ (.inl 0))) = A.F.key (.inl (anchorVar A j)) := by
  unfold anchorVar
  split <;> rfl

theorem anchorIndex (A : Single) (j : Fin A.v) :
    (A.F.numbering (.inl (anchorVar A j),1)).val = (A.variableIndex j).val := by
  unfold anchorVar Single.variableIndex
  split <;> exact (Nat.zero_add _).symm

namespace Drawing
variable {U V R : Type} {k : U → R} {x : U → Tape} {A : U → Single}
  (h : Drawing k x A)
include h

theorem varIndex (j : ∀ u, Fin (A u).v) (a : Count k x (fun u => (j u).val)) :
    Count k x (fun u => ((A u).variableIndex (j u)).val) := by
  have t := h.data.centerKey (i := fun u => ⟨0,(A u).live⟩) (.const _ _ 0) (.inl 0)
  have m := (h.data.active (j := j) a).select ((a.mul h.data.block).add (.const _ _ 0)) t
  have p := m.congr (fun u => anchorKey (A u) (j u))
  exact (h.data.middle (c := fun u => .inl (anchorVar (A u) (j u))) p).congr
    fun u => anchorIndex (A u) (j u)

theorem axis (j : ∀ u, Fin (A u).v) (a : Count k x (fun u => (j u).val)) :
    Signed k x (fun u => (A u).P.axis ((A u).variableIndex (j u))) :=
  h.inventory.sizes.middle.add (h.inventory.sizes.column (h.varIndex j a))

end Drawing
end TriAPX.Program
