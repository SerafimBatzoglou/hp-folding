module

public import SquareHP.GuardSpacing

/-! An entire horizontal run with all its intermediate H ranks. -/
@[expose] public section
namespace SquareHP.Draw

theorem Reads.level {c : ℕ → ℕ} {v : ℕ → Site} {a b : ℕ} (x z y : ℤ) (h : a ≤ b)
    (dist : z = x+118*((b:ℤ)-a)) (step : ∀ k, a ≤ k → k < b → c (k+1) = c k+118)
    (pos : ∀ k, a ≤ k → k ≤ b → v k = (x+118*((k:ℤ)-a),y)) :
    Reads c v a b (horiz x z y) := by
  have tick (k) (l : a ≤ k) (u : k ≤ b) :
      (c k:ℤ) = c a+118*((k:ℤ)-a) := by
    induction k, l using Nat.le_induction with
    | base => omega
    | succ k l ih =>
      have := ih (by omega)
      rw [step k l u]
      omega
  let f (t : ℕ) : Site := (x+((t:ℤ)-c a),y)
  refine ⟨f,?_,?_,?_,?_⟩
  · intro i l u
    have := tick i l u
    rw [pos i l u]
    exact Prod.ext (by dsimp only [f]; omega) rfl
  · intro t _ _
    apply neighbor
    dsimp only [f]
    omega
  · intro t u _ l _ eq
    have := congrArg Prod.fst eq
    dsimp only [f] at this
    omega
  intro t l u
  have := tick b h le_rfl
  exact ⟨rfl,by dsimp only [f]; omega,by dsimp only [f]; omega⟩

end SquareHP.Draw
