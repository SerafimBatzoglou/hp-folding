module

public import CubicHP.StackSearchOrder

/-! Recognize the first successful element, including ties and failure of every search test. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Slices

variable {U R : Type} {k : U → R} {x : U → Tape}

open Amplify

variable {A : U → Type} [∀ u, DecidableEq (A u)] {v : ∀ u, Numbering (A u)}
    {l : ∀ u, List (A u)} {p : ∀ u, A u → Bool} {e : ∀ u, A u}

theorem first (a : ∀ u, Lists (v u) (l u))
    (n : Count k x (fun u => (v u).n))
    (b : Count k x (Games.atIndex v e))
    (h : ∀ (W : Type) (g : W → U) (z : W → Tape) (j : ∀ w, A (g w)),
      Fast (fun w => k (g w)) z (fun w => x (g w)) →
      Count (fun w => k (g w)) z (Games.atIndex (fun w => v (g w)) j) →
      Fast (fun w => k (g w)) z (fun w => [p (g w) (j w)])) :
    Fast k x (fun u => [decide ((l u).find? (p u) = some (e u))]) := by
  let test := fun u (i : Fin (v u).n) => i.val < ((v u).idx (e u)).val →
    p u ((v u).idx.symm i) = false
  have prior : Fast k x (fun u => [decide (∀ i, test u i)]) := by
    apply Fast.allFin n test
    intro W g z j src idx
    have m := h W g z (fun w => (v (g w)).idx.symm (j w)) src
      (idx.congr fun _ => by simp [Games.atIndex])
    have t : Count _ _ (fun w => ((v (g w)).idx (e (g w))).val) := src.trans (b.pull g)
    apply ((t.le idx).guard (.const _ _ [true]) (m.map (!·))).congr
    intro w
    simp only [test,decide_eq_true_eq,List.map_cons,List.map_nil]
    split
    · rename_i le
      simp only [Nat.not_lt_of_ge le,false_implies,decide_true]
    · rename_i le
      simp only [Nat.lt_of_not_ge le,true_implies]
      cases p (g w) ((v (g w)).idx.symm (j w)) <;> rfl
  apply ((h U id x e (Fast.refl _ _) b).andBits prior).congr
  intro u
  simp only [List.cons.injEq,and_true]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq,(a u).first,test,id_eq]

end CubicHP.Machine.Stack.Slices
