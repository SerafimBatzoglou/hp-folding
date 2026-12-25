module

public import SquareFold.TokenCircle

/-! The ordinal center of each marked slot is available by the
time its partner is read. This is stronger than merely equating
the two counts at the end of a run. -/
@[expose] public section
namespace SquareFold.Alignment

variable {α β : Type} {L : List (α ⊕ β)} {x : α} {y : β} {i : ℕ}

theorem Balanced.eq (h : Balanced L) : (xs L).length = (ys L).length := by
  have := h.2
  unfold net at this
  omega

theorem Balanced.due (h : Balanced L) {A B : List (α ⊕ β)}
    (e : L=A++(.inr y::B)) : (ys A).length < (xs A).length := by
  have z := h.1 (A++[.inr y]) B (by rw [e,List.append_assoc]; rfl)
  rw [net_append,net_y,net_nil] at z
  unfold net at z
  omega

theorem split_partner (h : (ys L)[i]? = some y) :
    ∃ A B, L=A++(.inr y::B) ∧ (ys A).length=i := by
  induction L generalizing i with
  | nil => simp [ys] at h
  | cons t L ih =>
    cases t with
    | inl a =>
      obtain ⟨A,B,rfl,e⟩ := ih h
      exact ⟨.inl a::A,B,rfl,e⟩
    | inr b =>
      change (b::ys L)[i]? = some y at h
      cases i with
      | zero =>
        have := Option.some.inj h
        subst b
        exact ⟨[],L,rfl,rfl⟩
      | succ i =>
        obtain ⟨A,B,rfl,e⟩ := ih (i := i) h
        exact ⟨.inr b::A,B,rfl,by change (b::ys A).length = _; rw [List.length_cons,e]⟩

theorem Balanced.order (h : Balanced L) {j : ℕ} (le : i ≤ j)
    (a : (xs L)[i]? = some x) (b : (ys L)[j]? = some y) :
    ∃ A B, L=A++(.inr y::B) ∧ (ys A).length=j ∧ (xs A)[i]? = some x := by
  obtain ⟨A,B,e,q⟩ := split_partner b
  have l := h.due e
  have g : xs L = xs A ++ xs (.inr y::B) := by rw [e,xs,List.filterMap_append]; rfl
  rw [g,List.getElem?_append_left (by omega)] at a
  exact ⟨A,B,e,q,a⟩

theorem Balanced.ordinal (h : Balanced L) (a : (xs L)[i]? = some x) (b : (ys L)[i]? = some y) :
    ∃ A B, L=A++(.inr y::B) ∧ (ys A).length=i ∧ (xs A)[i]? = some x :=
  h.order (Nat.le_refl _) a b

theorem Balanced.between (h : Balanced L) {j : ℕ} (lt : i < j)
    (a : (xs L)[i]? = some x) (b : (ys L)[j]? = some y) :
    ∃ A B C t, L=A++(.inr t::B)++(.inr y::C) ∧ (xs A)[i]? = some x := by
  obtain ⟨D,C,e,q⟩ := split_partner b
  have r : i < (ys D).length := by omega
  obtain ⟨A,B,g,v⟩ := split_partner (List.getElem?_eq_getElem r)
  rw [g] at e
  have p : L=A++(.inr ((ys D)[i])::(B++(.inr y::C))) := by rw [e,List.append_assoc]; rfl
  have := h.due p
  rw [p,xs,List.filterMap_append] at a
  unfold xs at this
  rw [List.getElem?_append_left (by omega)] at a
  exact ⟨A,B,C,_,e,a⟩

end SquareFold.Alignment
