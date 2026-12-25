module

public import SquareFold.CutSpans
public import SquareFold.DrawingTile

/-! Height monotonicity on both sides of an inner drawing. -/
@[expose] public section
namespace SquareFold.Sweep
open SquareHP Rung Drawing

def Rising (p : ℤ → Site) (d : ℤ) :=
  ∀ i, 0 ≤ i → i < d → (p i).2 ≤ (p (i+1)).2

def Peak (p : ℤ → Site) (d : ℤ) :=
  ∃ k, 0 ≤ k ∧ k ≤ d ∧ Rising p k ∧
    ∀ i, k ≤ i → i < d → (p (i+1)).2 ≤ (p i).2

variable {p : ℤ → Site} {d e a b : ℤ}

private theorem single_column (p : ℤ → Site) (a b y : ℤ)
    (order : (∀ i, a ≤ i → i < b → (p i).2 ≤ (p (i+1)).2) ∨
      (∀ i, a ≤ i → i < b → (p (i+1)).2 ≤ (p i).2)) :
    ∃ x, ∀ i, a ≤ i → i < b → Cross y (p i) (p (i+1)) → (p i).1 = x := by
  have unique (i j : ℤ) (il : a ≤ i) (ij : i < j) (jr : j < b)
      (u : Cross y (p i) (p (i+1))) (v : Cross y (p j) (p (j+1))) : False := by
    unfold Cross at u v
    rcases order with up|dn
    · have := up i il (by omega)
      have := up j (by omega) jr
      have mid : (p (i+1)).2 ≤ (p j).2 := by
        clear u v
        have le : i+1 ≤ j := by omega
        clear * - il le jr up
        induction j, le using Int.leInduction with
        | base => exact le_rfl
        | succ j _ ih => exact (ih (by omega)).trans (up j (by omega) (by omega))
      omega
    have := dn i il (by omega)
    have := dn j (by omega) jr
    have mid : (p j).2 ≤ (p (i+1)).2 := by
      have le : i+1 ≤ j := by omega
      clear * - il le jr dn
      induction j, le using Int.leInduction with
      | base => exact le_rfl
      | succ j _ ih => exact (dn j (by omega) (by omega)).trans (ih (by omega))
    omega
  by_cases h : ∃ i, a ≤ i ∧ i < b ∧ Cross y (p i) (p (i+1))
  · obtain ⟨i,l,r,c⟩ := h
    refine ⟨(p i).1,fun j u v w => ?_⟩
    rcases lt_trichotomy i j with lt|eq|gt
    · exact (unique i j l lt v c w).elim
    · rw [eq]
    exact (unique j i u gt r w c).elim
  exact ⟨0,fun i l r c => (h ⟨i,l,r,c⟩).elim⟩

theorem Peak.narrow (h : Peak p d) : Narrow p d 2 := by
  obtain ⟨k,_,_,u,v⟩ := h
  intro y
  obtain ⟨x,left⟩ := single_column p 0 k y (Or.inl u)
  obtain ⟨z,right⟩ := single_column p k d y (Or.inr v)
  refine ⟨{x,z},(Finset.card_insert_le _ _).trans (by simp),?_⟩
  intro i l r c
  rw [Finset.mem_insert,Finset.mem_singleton]
  rcases lt_or_ge i k with s|s
  · exact Or.inl (left i l s c)
  exact Or.inr (right i s r c)

variable {f g : ℕ} {R : ℤ} {t : Tile f g d e}

def Climb (t : Tile f g d e) := Rising t.a.path d ∧ Rising t.b.path e

theorem Climb.wrap (u : Climb t) {z : Fill g (R-d-e)} (h : Peak z.path (R-d-e)) :
    Peak (t.wrap z).path R := by
  obtain ⟨k,l,r,left,right⟩ := h
  have := t.a.len
  have := t.b.len
  change Peak (t.wrapTrail z).path R
  refine ⟨d+k,by omega,by omega,?_,?_⟩
  · intro i il ir
    by_cases a : i < d
    · rw [t.keepA z a.le,t.keepA z (by omega)]
      exact u.1 i il a
    rw [t.keepP z (by omega) (by omega),t.keepP z (by omega) (by omega),
      show i+1-d=i-d+1 by omega]
    exact add_le_add_right (left (i-d) (by omega) (by omega)) t.y
  intro i il ir
  by_cases a : i < R-e
  · rw [t.keepP z (by omega) (by omega),t.keepP z (by omega) (by omega),
      show i+1-d=i-d+1 by omega]
    exact add_le_add_right (right (i-d) (by omega) (by omega)) t.y
  rw [t.keepB z (by omega),t.keepB z (by omega),show R-i=R-(i+1)+1 by omega]
  exact u.2 _ (by omega) (by omega)

end SquareFold.Sweep
