module

public import SquareFold.Script

/-! A successful schedule cannot consume two ranks twice. This gives
a depth bound without assuming the gaps are tightly spaced. -/
@[expose] public section
namespace SquareFold.Circle
variable {n : ℕ}

def window (X : Fin n → ℤ) (i j : Fin n) :=
  Finset.univ.filter fun k => X i ≤ X k ∧ X k ≤ X j

theorem nested {X : Fin n → ℤ} {i j : Fin n} {r : Mask} {m : Move n}
    (ok : Test X i j r m) : (window X m.x m.y).card + 2 ≤ (window X i j).card := by
  obtain ⟨a,b,c,_⟩ := ok
  have sub : insert i (insert j (window X m.x m.y)) ⊆ window X i j := by
    intro k hk
    simp only [Finset.mem_insert,window,Finset.mem_filter,Finset.mem_univ,true_and] at hk ⊢
    rcases hk with rfl|rfl|h <;> omega
  have l : i ∉ insert j (window X m.x m.y) := by
    simp only [Finset.mem_insert,window,Finset.mem_filter,Finset.mem_univ,true_and]
    rintro (rfl|h) <;> omega
  have u : j ∉ window X m.x m.y := by
    simp only [window,Finset.mem_filter,Finset.mem_univ,true_and]
    omega
  have h := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem l,Finset.card_insert_of_notMem u] at h
  exact h

theorem depth {X : Fin n → ℤ} {i j : Fin n} {r : Mask} {p : List (Move n)}
    (ord : X i < X j) (ok : check X i j r p = true) :
    2*p.length+2 ≤ (window X i j).card := by
  induction p generalizing i j r with
  | nil =>
    have sub : ({i,j} : Finset (Fin n)) ⊆ window X i j := by
      intro k hk
      simp only [Finset.mem_insert,Finset.mem_singleton,window,Finset.mem_filter,
        Finset.mem_univ,true_and] at hk ⊢
      rcases hk with rfl|rfl <;> omega
    have eq : i ≠ j := fun e => (ne_of_lt ord) (congrArg X e)
    simpa [eq] using Finset.card_le_card sub
  | cons m ms ih =>
    rw [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    have a := nested ok.1
    have b := ih ok.1.2.1 ok.2
    rw [List.length_cons]
    omega

theorem max_depth {X : Fin n → ℤ} {i j : Fin n} {r : Mask} {m : Move n} {ms : List (Move n)}
    (ok : check X i j r (m::ms) = true) : (m::ms).length ≤ (n-2)/2 := by
  have h := ok
  rw [check,Bool.and_eq_true,decide_eq_true_eq] at h
  have a := depth (h.1.1.trans (h.1.2.1.trans h.1.2.2.1)) ok
  have b := Finset.card_le_univ (window X i j)
  rw [Fintype.card_fin] at b
  omega

end SquareFold.Circle
