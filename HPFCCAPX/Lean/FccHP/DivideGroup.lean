module

public import FccHP.Subdivide

/-! Split any initial group of strands from the single assembled word.
The trailing separator, if present, is charged to this group. -/
@[expose] public section
namespace FccHP
variable {w : Word} {o e a b c d n m q k M : ℕ} {L : Alphabet q k M}
  {I J : Type} {x : Idx w}

theorem divide_group (xs : Fin n → List (Tag q)) (ss : List (List (Tag q)))
    (h : Enclosed w o (L.assemble d (List.ofFn xs ++ ss))) :
    ∃ a, o ≤ a ∧
      a+(L.assemble d ss).length = o+(L.assemble d (List.ofFn xs ++ ss)).length ∧
      Divide w o a (fun i => L.strand (xs i)) (offsets d o (fun i => L.strand (xs i))) ∧
       Enclosed w a (L.assemble d ss) := by
  induction n generalizing o with
  | zero =>
    rw [List.ofFn_zero,List.nil_append] at h ⊢
    exact ⟨o,le_rfl,rfl,Divide.empty _ o w,h⟩
  | succ n ih =>
    rw [List.ofFn_succ,List.cons_append,Alphabet.assemble] at h ⊢
    let rest := List.ofFn (fun i : Fin n => xs i.succ) ++ ss
    let gap := if rest.isEmpty then 0 else d
    have front := h.left (EndsP.append (spacer_cost L gap).ends (L.assemble_ends d rest))
    have tail := h.right (L.strand_ends _)
    have skip := tail.text.before
    have next := tail.right (spacer_cost L gap).ends
    rw [spacer_length] at next
    obtain ⟨a,le,eq,r,last⟩ := ih (fun i => xs i.succ) next
    have blank : ∀ x : Idx w, o+(L.strand (xs 0)).length ≤ x.val →
        x.val < o+(L.strand (xs 0)).length+gap → ¬ Center x := by
      intro x low high mid
      have bad := (mem_hs.mp mid.1).symm.trans (skip.spacer_P low high)
      cases bad
    have t := Divide.cons (parts := fun i => L.strand (xs i))
      front (Nat.le_add_right _ gap) le blank r
    have off : offsets d o (fun i => L.strand (xs i)) = Fin.cases (motive := fun _ => ℕ) o
        (offsets d (o+(L.strand (xs 0)).length+gap) (fun i => L.strand (xs i.succ))) := by
      funext i
      rw [offsets]
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        have nz : rest.isEmpty = false := by
          apply List.isEmpty_eq_false_iff.mpr
          intro empty
          have eq' := congrArg List.length empty
          simp [rest] at eq'
          have := i.isLt
          omega
        rw [show gap = d by simp [gap,nz]]
    rw [off]
    refine ⟨a,by omega,?_,t,last⟩
    rw [List.length_append,List.length_append,spacer_length,eq]
    simp only [Nat.add_assoc]

end FccHP
