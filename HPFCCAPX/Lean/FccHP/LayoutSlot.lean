module

public import FccHP.LayoutCells

/-! Each of the k+1 delimiter-test positions lies inside the initial window, even when T is zero. -/
@[expose] public section
namespace FccHP.Layout
open Source Verifier Protect NPComplete.CookLevin
open Format (Data)
variable {D : Source.Device} {d r k n m t : ℕ} {X Y : Type}

variable (u : Data) (h : limit u k ≤ r)

def start (u : Data) := (pairBits u []).length

theorem start_eq : start u = 2*u.length+1 := by simp [start,pairBits_length]

def slot (r : ℕ) (j : Fin (k+1)) := loc r ((start u:ℤ)+j.val)

include h in
theorem slot_iff (x : Axis r) (j : Fin (k+1)) :
    slot u r j = x ↔ offset r x = (start u:ℤ)+j.val := by
  unfold slot
  rw [start_eq]
  unfold limit at h
  constructor
  · rintro rfl
    apply inside <;> omega
  intro e
  apply Fin.ext
  unfold loc
  unfold offset at e
  split <;> simp only <;> omega

def extra (k : ℕ) := 1+(k+1)*(1+1)

include h in
theorem first_cost (x : Pins D r) :
    (first u k x).cost = 1 + ∑ j : Fin (k+1), if slot u r j = x.1 then extra k else 0 := by
  have g (j : Fin (k+1)) := slot_iff u h x.1 j
  simp only [first,loadAt]
  rw [← show start u = (pairBits u []).length from rfl]
  by_cases good : (start u:ℤ) ≤ offset r x.1 ∧ offset r x.1 ≤ (start u:ℤ)+k
  · let j : Fin (k+1) := ⟨(offset r x.1).toNat-start u,by omega⟩
    have e : slot u r j = x.1 := (g _).mpr (by unfold j; simp only; omega)
    rw [Finset.sum_eq_single j,ite_eq_left e,ite_eq_right (by omega),ite_eq_right (by omega)]
    · have z : (present k ((offset r x.1).toNat-start u)).cost = extra k :=
        existsCost _ _ (fun _ => rfl)
      rw [ask,dite_eq_left (show (offset r x.1).toNat-start u < k+1 from j.isLt),
        Form.cost,z,Form.cost,add_zero,add_comm]
    · intro l _ v
      apply ite_eq_right
      intro a
      have y := (g _).mp a
      have t := (g _).mp e
      exact v (Fin.ext (by omega))
    simp
  have z (j : Fin (k+1)) : slot u r j ≠ x.1 := fun eq => by
    have := (g _).mp eq
    omega
  simp only [z,↓reduceIte,Finset.sum_const_zero,add_zero]
  split_ifs
  · rfl
  · rfl
  rw [ask,dite_eq_right (show ¬(offset r x.1).toNat-start u < k+1 from by
    omega)]
  rfl

end FccHP.Layout
