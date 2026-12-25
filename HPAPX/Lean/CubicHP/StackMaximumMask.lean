module

public import CubicHP.StackPreferMask

/-! Visit slices from last to first using one fixed-width mask of auxiliary state. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Slices

open Amplify
variable {U R : Type} {k : U → R} {x : U → Tape}
    {V : U → Type} [∀ u, DecidableEq (V u)] [∀ u, Fintype (V u)]
    {v : ∀ u, Numbering (V u)} {m : U → ℕ}
    {p : ∀ u, Fin (m u) → Finset (V u)}

theorem maximum (n : Count k x (fun u => (v u).n)) (l : Count k x m)
    (h : Reads k x v p) :
    Fast k x (fun u => setBits (v u) (largest (p u) (List.finRange (m u)))) := by
  let s := fun u j => setBits (v u) (round (p u) j)
  have base : Fast k x (fun u => s u 0) := by
    simp only [s,zero]
    exact Fast.setEmpty n
  have space : RangeBound k x m s := by
    intro r
    obtain ⟨P,e⟩ := n.bound r
    exact ⟨P,fun u key _ _ => by simp only [s,setBits_size]; exact e u key⟩
  have next : Advance k x m s := by
    let i := fun v : Visit m => v.2.val
    have idx := Advance.index k x m s
    have current := Advance.state k x m s
    have size := l.atStep (s := s) m
    have len := n.atStep (s := s) m
    have src := Advance.source k x m s
    apply (idx.succ.le size).branch
    · let D := {z : Visit m // decide (i z + 1 ≤ m z.1) = true}
      let f := fun z : D => z.val.1
      have lt (z : D) : i z.val < m (f z) := of_decide_eq_true z.property
      let j := fun z : D => back (m (f z)) (i z.val) (lt z)
      have q := h D f _ j (src.pull Subtype.val) ((size.sub idx.succ).pull Subtype.val)
      apply (preferFast (v := fun z => v (f z))
        (s := fun z => p (f z) (j z)) (t := fun z => round (p (f z)) (i z.val))
        (len.pull Subtype.val) q (current.pull Subtype.val)).congr
      intro z
      exact congrArg (setBits _) (step (p (f z)) _ (lt z)).symm
    · apply (current.pull Subtype.val).congr
      intro z
      exact congrArg (setBits _) (done (p z.val.1) z.val.2.val
        (Nat.le_of_not_gt (of_decide_eq_false z.property))).symm
  apply (Fast.fold (a := s) l base space next).congr
  intro u
  simp [s,round]

end CubicHP.Machine.Stack.Slices
