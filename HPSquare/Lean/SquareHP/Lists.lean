module

public import SquareHP.Plan

/-! Explicit list distances satisfy the pointwise synchronization rules. -/
@[expose] public section
namespace SquareHP.Rails.Size.Plan
variable (P : Plan) (l r x : ℕ)

def dist : Kind → ℕ
  | .plain => 118
  | .link => P.link l
  | .move j b => P.movement l j b
  | .code j u => P.size.codeLength r j u
  | .active j _ => P.activation l r j

def listStep := P.dist l r (P.size.kind l x)

theorem legal_listStep : Legal (P.listStep l r x) := by
  have h := P.size.kind_ok l x
  unfold listStep
  generalize P.size.kind l x = k at h ⊢
  cases k with
  | plain => exact (by unfold Legal; decide : Legal 118)
  | link => exact P.legal_link l
  | move j b => exact P.legal_move l j b
  | active j _ => exact P.legal_activation l r j
  | code j u =>
    exact P.size.legal_code h.1 r u

theorem list_code {j u : ℕ} (a : j ≤ P.size.countF l) (b : u ≤ 3) :
    P.listStep l r (codePos P.size.baseLink (P.size.pitch l) j u) = P.size.codeLength r j u := by
  rw [listStep,P.size.code_kind l a b,dist]

theorem list_active {j : ℕ} (a : j < P.size.countF l) :
    P.listStep l r (slot P.size.baseLink (P.size.pitch l) (31+33*j)) = P.activation l r j ∧
    P.listStep l r (slot P.size.baseLink (P.size.pitch l) (33+33*j)) = P.activation l r j := by
  rw [listStep,listStep,P.size.slot_kind,P.size.slot_kind,(at_active a).1,(at_active a).2]
  exact ⟨rfl,rfl⟩

theorem list_move {j : ℕ} (a : j ≤ P.size.countF l) :
    P.listStep l r (slot P.size.baseLink (P.size.pitch l) (10+33*j)) = P.movement l j false ∧
    P.listStep l r (slot P.size.baseLink (P.size.pitch l) (29+33*j)) = P.movement l j true := by
  rw [listStep,listStep,P.size.slot_kind,P.size.slot_kind,(at_move a).1,(at_move a).2]
  exact ⟨rfl,rfl⟩

theorem list_link :
    P.listStep l r P.size.baseLink = P.link l ∧
    P.listStep l r (slot P.size.baseLink (P.size.pitch l) (39+33*P.size.countF l)) = P.link l := by
  have e := P.size.slot_kind l 0
  rw [(at_link _).1] at e
  simp only [slot,Nat.zero_mul,Nat.add_zero] at e
  rw [listStep,listStep,e,P.size.slot_kind,(at_link _).2]
  exact ⟨rfl,rfl⟩

theorem list_inner (row : r = 1 ∨ r = 3) : P.size.InnerRule l (P.listStep l r) := by
  intro j hj u hu
  rw [P.list_code l r hj hu]
  exact P.size.inner_code hj u row

theorem list_boundary (outer : Bool) (row : if outer then r = 0 ∨ r = 4 else r = 2) :
    P.size.BoundaryRule l outer (P.listStep l r) := by
  intro a _ large
  have h := P.size.kind_ok l a
  unfold listStep at large ⊢
  generalize P.size.kind l a = k at h large ⊢
  cases k with
  | plain => exact False.elim ((Nat.lt_irrefl 118) large)
  | link => exact Or.inl (h outer)
  | move j b => exact Or.inl (h outer)
  | active j b =>
    cases outer
    · have e : r = 2 := row
      simp [dist,activation,e] at large
    · exact Or.inl h
  | code j u =>
    refine Or.inr ⟨j,h.1,u,h.2.1,h.2.2,?_⟩
    have pos := (P.size.V_bounds h.1 u).2.2
    cases outer
    · have e : r = 2 := row
      rw [dist,e,codeLength,tollWidth]
      simp only [Bool.false_eq_true,↓reduceIte]
      omega
    · have e : r = 0 ∨ r = 4 := row
      rw [dist,codeLength,tollWidth]
      simp only [↓reduceIte]
      split_ifs <;> omega

end SquareHP.Rails.Size.Plan
