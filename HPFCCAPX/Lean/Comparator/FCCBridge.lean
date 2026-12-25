import FCCSpec
import FccHP.Hardness

/-! Bridge from the certified library to the independent FCC statement. -/
namespace FCCSpec
open FccHP NPComplete.CookLevin

private theorem small (x : ℤ) (a : x^2 ≤ 2) : -1 ≤ x ∧ x ≤ 1 := by
  constructor
  · by_contra! h
    have b : x ≤ -2 := by omega
    nlinarith
  · by_contra! h
    have b : 2 ≤ x := by omega
    nlinarith

theorem shell (v : Site) : norm2 v = 2 ↔ v ∈ FccHP.dirs := by
  constructor
  · obtain ⟨x,y,z⟩ := v
    intro h
    change x^2 + y^2 + z^2 = 2 at h
    obtain ⟨a,b⟩ := small x (by nlinarith [sq_nonneg y,sq_nonneg z])
    obtain ⟨c,d⟩ := small y (by nlinarith [sq_nonneg x,sq_nonneg z])
    obtain ⟨e,f⟩ := small z (by nlinarith [sq_nonneg x,sq_nonneg y])
    interval_cases x <;> interval_cases y <;> interval_cases z <;>
      first | decide | exact absurd h (by decide)
  exact (show ∀ u ∈ FccHP.dirs, norm2 u = 2 by decide) v

theorem moves (i : Fin 16) : direction i.val = StepCode.step i :=
  (show ∀ j : Fin 16, direction j.val = StepCode.step j by decide) i

variable {w a : Bits} {k : ℕ}

def indices (w : Bits) : Fin w.length ≃ Idx (Format.word w) :=
  finCongr (by simp [Format.word])

theorem letter (i : Fin w.length) :
    indices w i ∈ hs (Format.word w) ↔ w.get i = true := by
  rw [FccHP.mem_hs]
  simp [indices,Format.word,List.get_eq_getElem,finCongr]
  rfl

def coords (f : Fold (Format.word w)) : Positions w := fun i => f.pos (indices w i)

theorem legal (f : Fold (Format.word w)) : Legal w (coords f) :=
  ⟨f.unique.comp (indices w).injective, fun _ => f.lattice _,
    fun _ _ h => (shell _).mpr (f.step _ _ h)⟩

def liftWalk (p : Positions w) (h : Legal w p) : Fold (Format.word w) where
  pos i := p ((indices w).symm i)
  lattice _ := h.2.1 _
  unique := h.1.comp (indices w).symm.injective
  step _ _ e := (shell _).mp (h.2.2 _ _ e)

theorem coords_lift (p : Positions w) (h : Legal w p) : coords (liftWalk p h) = p := by
  funext i
  simp [coords,liftWalk]

theorem count_eq (f : Fold (Format.word w)) : contacts w (coords f) = f.score := by
  rw [contacts, Finset.card_filter, Fintype.sum_prod_type, Fold.score]
  have lift (u : Idx (Format.word w) → ℕ) :
      ∑ i ∈ hs (Format.word w), u i =
      ∑ i : Fin w.length, if w.get i then u (indices w i) else 0 := by
    rw [hs, Finset.sum_filter, ← Equiv.sum_comp (indices w)]
    apply Finset.sum_congr rfl
    intro i _
    simp only [← mem_hs, letter]
  rw [lift]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only
  rw [Finset.card_filter,lift]
  by_cases hi : w.get i = true
  · rw [ite_eq_left hi]
    apply Finset.sum_congr rfl
    intro j _
    simp only [hi, true_and, ite_and, shell, coords]
    rfl
  rw [ite_eq_right hi]
  apply Finset.sum_eq_zero
  intro j _
  exact ite_eq_right (fun h => hi h.1)

theorem block_eq (a : Bits) (i : ℕ) : block a i = Scan.index a i := by
  simp only [block, Scan.index, Scan.cell, Nat.mul_comm 4 i, Nat.add_zero]

end FCCSpec
