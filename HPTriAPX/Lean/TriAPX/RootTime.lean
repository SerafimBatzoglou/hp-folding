module
public import TriAPX.ReturnTime

/-! Follow predecessors for a bounded number of steps. This computes
the specified root even on a query at a polar letter. -/
@[expose] public section
namespace TriAPX.Program
open CubicHP.Machine CubicHP.Machine.Stack CubicHP.Amplify Patch Finset Formula

def Letters {U R : Type} (k : U → R) (x : U → Tape) (w : U → Word) :=
  Fast k x (fun u => binary (Binary.bits (w u)))

def earlier {w : Word} (i : Idx w) :=
  if 2 ≤ i.val ∧ backTwo i ∈ hs w then backTwo i else i

def rewind {w : Word} (i : Idx w) : ℕ → Idx w
  | 0 => i
  | n+1 => earlier (rewind i n)

theorem rewind_le {w : Word} (i : Idx w) (n : ℕ) : (rewind i n).val ≤ i.val := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [rewind,earlier]
    split
    · exact (Nat.sub_le _ _).trans ih
    exact ih

theorem rewind_root {w : Word} (i : Idx w) (n : ℕ) :
    root w (rewind i n) = root w i ∧
      (rewind i n = root w i ∨ (rewind i n).val + n ≤ i.val) := by
  induction n with
  | zero =>
    refine ⟨rfl,?_⟩
    rw [rewind]
    exact Or.inr le_rfl
  | succ n ih =>
    rw [rewind]
    let j := rewind i n
    have e : root w j = root w i := ih.1
    have a : root w j = root w (earlier j) := by
      unfold earlier
      split
      · rename_i h
        rw [root,dite_eq_left h]
      rfl
    refine ⟨a.symm.trans e,?_⟩
    change earlier j = _ ∨ (earlier j).val + (n+1) ≤ i.val
    by_cases t : 2 ≤ j.val ∧ backTwo j ∈ hs w
    · have ne : j ≠ root w i := by
        have le := (root_spec t.2).2
        rw [← e,root,dite_eq_left t]
        have lt : (backTwo j).val < j.val := by
          have := t.1
          simp only [backTwo]
          omega
        exact fun q => (le.trans_lt lt).ne (congrArg Fin.val q.symm)
      have b : j.val + n ≤ i.val := ih.2.resolve_left ne
      right
      rw [earlier,ite_eq_left t]
      have := t.1
      simp only [backTwo]
      omega
    left
    rw [← e,root,dite_eq_right t,earlier,ite_eq_right t]

theorem endRewind {w : Word} (i : Idx w) : rewind i (i.val+1) = root w i :=
  (rewind_root i (i.val+1)).2.resolve_right (by omega)

namespace Letters
variable {U V R : Type} {k : U → R} {x : U → Tape} {w : U → Word}
  {i j : ∀ u, Idx (w u)}
  (h : Letters k x w)
include h

theorem pull {g : V → U} {z : V → Tape}
    (src : Fast (fun v => k (g v)) z (fun v => x (g v))) :
    Letters (fun v => k (g v)) z (fun v => w (g v)) := src.trans (Fast.pull h g)

theorem length : Count k x (fun u => (w u).length) :=
  (Count.len h).congr (fun _ => (binary_length _).trans (Binary.length _))

theorem hot (a : Count k x (fun u => (i u).val)) :
    Check k x (fun u => i u ∈ hs (w u)) := by
  have t := (Binary.access h a).truth (fun b => decide (b = 1))
  refine ⟨_,t,?_⟩
  intro u
  have l : (i u).val < (Binary.bits (w u)).length := by rw [Binary.length]; exact (i u).isLt
  rw [Binary.loadBit,List.getElem?_eq_getElem l]
  simp [Binary.bits,List.get_eq_getElem]

theorem canStep (a : Count k x (fun u => (i u).val)) :
    Check k x (fun u => 2 ≤ (i u).val ∧ backTwo (i u) ∈ hs (w u)) :=
  (Check.le (.const _ _ 2) a).and (h.hot (i := fun u => backTwo (i u)) (a.sub (.const _ _ 2)))

theorem rootTime (a : Count k x (fun u => (i u).val)) :
    Count k x (fun u => (root (w u) (i u)).val) := by
  let n := fun u => (i u).val+1
  let v := fun u r => (rewind (i u) r).val
  let s := fun u r => unary (v u r)
  have z : Count k x (fun u => v u (n u)) := by
    apply Fast.fold (a := s) a.succ
    · exact a
    · exact a.bound.range (v := v) fun _ _ _ => rewind_le _ _
    have t : Count _ _ (fun y : Stack.Visit n => v y.1 y.2.val) := Advance.state k x n s
    have r := (h.pull (Advance.source k x n s)).canStep
      (i := fun y : Stack.Visit n => rewind (i y.1) y.2.val) t
    exact (r.select (t.sub (.const _ _ 2)) t).congr fun _ => by
      dsimp only [v,rewind,earlier]
      split <;> rfl
  exact z.congr fun u => congrArg Fin.val (endRewind (i u))

end Letters
end TriAPX.Program
