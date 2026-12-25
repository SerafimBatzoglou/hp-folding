module

public import CubicHP.ClauseLoss

/-! Rotate each clause so its special row receives a true literal.
    The other two rows use exactly the two remaining occurrences. -/
@[expose] public section
namespace CubicHP.Clause
open Token
variable {l m : ℕ} {F : Formula l m} {C : Cycle F} {M : Finset (Fin (triples l))}

def rotate (k i : Fin 3) : Fin 3 := ⟨(k.val+i.val)%3,by omega⟩
theorem rot_zero (k : Fin 3) : rotate k 0 = k := by decide +revert
theorem rot_inj (k : Fin 3) : Function.Injective (rotate k) := by
  intro a b h
  exact (show ∀ k a b, rotate k a = rotate k b → a = b by decide) k a b h

def low (j : Fin 3) : Bit := ⟨j.val-1,by omega⟩
theorem fill_low (j : Fin 3) : j ≠ 0 → fill (low j) = j := by decide +revert

variable (F : Formula l m) (x : Assignment m) (k : Fin l → Fin 3)

def shifted (i : Occ l) : Occ l := (i.1,rotate (k i.1) i.2)

theorem shifted_inj : Function.Injective (shifted k) := by
  rintro ⟨c,i⟩ ⟨d,j⟩ h
  simp only [shifted,Prod.mk.injEq] at h
  obtain ⟨rfl,e⟩ := h
  rw [rot_inj _ e]

def chooseRow : Row l → Token l
  | .inl i => choice i (x (F.var i))
  | .inr i =>
    let z := shifted k i
    if i.2 = 0 then special z else spare z (x (F.var z)) (low i.2)

theorem choose_first (r : Row l) : first (chooseRow F x k r) = r := by
  cases r with
  | inl => rfl
  | inr i =>
    simp only [chooseRow]
    split
    · rename_i h
      exact congrArg Sum.inr (Prod.ext rfl h.symm)
    · rename_i h
      exact congrArg Sum.inr (Prod.ext rfl (fill_low _ h))

theorem clause_second (C : Cycle F) (i : Occ l) :
    second C (chooseRow F x k (.inr i)) = .inr i := by
  suffices h : second C (chooseRow F x k (.inr i)) = first (chooseRow F x k (.inr i)) by
    exact h.trans (choose_first F x k _)
  simp only [chooseRow]
  split <;> rfl

def alternatives : Row l → Alt l
  | .inl i => (i,neg (x (F.var i)))
  | .inr i => (shifted k i,x (F.var (shifted k i)))

theorem choose_third (hit : ∀ c, x (F.var (c,k c)) = F.sign (c,k c)) (r : Row l) :
    third F (chooseRow F x k r) = alternatives F x k r := by
  rcases r with i|⟨c,i⟩
  · rfl
  · simp only [chooseRow]
    split
    · rename_i h
      subst i
      simp [alternatives,third,shifted,rot_zero,hit]
    · rfl

end CubicHP.Clause
