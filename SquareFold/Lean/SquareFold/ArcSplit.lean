module

public import SquareFold.ArcSum

/-! Cutting a circular list at positive transitions. The sum bound
and integrality suffice, including empty and one-element lists. -/
@[expose] public section
namespace SquareFold.Alignment
variable {α : Type} {R : α → α → Prop} {c : α → α → ℤ} {L : List α}

def onCircle (R : α → α → Prop) (L : List α) :=
  ∀ M, List.IsRotated L M → M.IsChain R

def intact (R : α → α → Prop) (c : α → α → ℤ) (x y : α) := R x y ∧ c x y = 0

theorem inside_nonneg (h : L.IsChain R) (p : ∀ x y, R x y → 0 ≤ c x y) :
    0 ≤ inside c L := by
  induction L with
  | nil => exact le_rfl
  | cons x L ih =>
    cases L with
    | nil => exact le_rfl
    | cons y L =>
      obtain ⟨a,b⟩ := List.isChain_cons_cons.mp h
      rw [inside]
      exact add_nonneg (p x y a) (ih b)

theorem inside_zero (h : L.IsChain R) (p : ∀ x y, R x y → 0 ≤ c x y)
    (s : inside c L ≤ 0) : L.IsChain (intact R c) := by
  induction L with
  | nil => simp
  | cons x L ih =>
    cases L with
    | nil => simp
    | cons y L =>
      obtain ⟨a,b⟩ := List.isChain_cons_cons.mp h
      rw [inside] at s
      have u := p x y a
      have v := inside_nonneg b p
      exact .cons_cons ⟨a,by omega⟩ (ih b (by omega))

theorem cut_second (h : L.IsChain R) (p : ∀ x y, R x y → 0 ≤ c x y)
    (s : inside c L ≤ 1) :
    ∃ A B, L = A++B ∧ (A = [] → L = []) ∧
      A.IsChain (intact R c) ∧ B.IsChain (intact R c) := by
  induction L with
  | nil => exact ⟨[],[],rfl,id,.nil,.nil⟩
  | cons x L ih =>
    cases L with
    | nil => exact ⟨[x],[],rfl,id,by simp,.nil⟩
    | cons y L =>
      obtain ⟨a,b⟩ := List.isChain_cons_cons.mp h
      rw [inside] at s
      have u := p x y a
      by_cases z : c x y = 0
      · obtain ⟨A,B,e,n,t,v⟩ := ih b (by omega)
        cases A with
        | nil => simp at n
        | cons w A =>
          have eq : y = w := (List.cons.inj e).1
          subst w
          exact ⟨x::y::A,B,congrArg (x :: ·) e,by simp,.cons_cons ⟨a,z⟩ t,v⟩
      exact ⟨[x],y::L,rfl,by simp,by simp,inside_zero b p (by omega)⟩

theorem two_arcs (h : onCircle R L) (p : ∀ x y, R x y → 0 ≤ c x y)
    (s : circuit c L ≤ 2) :
    ∃ A B, List.IsRotated L (A++B) ∧ A.IsChain (intact R c) ∧ B.IsChain (intact R c) := by
  obtain ⟨M,r,t⟩ := cut_first s
  obtain ⟨A,B,rfl,_,a,b⟩ := cut_second (h M r) p t
  exact ⟨A,B,r,a,b⟩

end SquareFold.Alignment
