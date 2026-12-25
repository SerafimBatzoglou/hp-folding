module

public import CubicHP.MeanSquare

/-! A graph specified by permutations, one per port. The mean operator
    preserves sums and contracts energy. -/
@[expose] public section
namespace CubicHP.Mix

variable {V A B : Type} [Fintype V] [Fintype A] [Fintype B]

abbrev Moves (V A : Type) := A → Equiv.Perm V

def walk (G : Moves V A) (f : V → ℚ) (x : V) := mean fun i => f (G i x)

theorem average_bound [Nonempty A] (u : A → V → ℚ) :
    energy (fun x => mean fun i => u i x) ≤ mean (fun i => energy (u i)) := by
  have b := Finset.sum_le_sum (s := Finset.univ) fun x _ => mean_sq (fun i => u i x)
  rw [mean_sum (fun x i => u i x ^ 2)] at b
  exact b

variable (G : Moves V A)

omit [Fintype V] in
theorem walk_sub (f g : V → ℚ) : walk G (f-g) = walk G f - walk G g := by
  funext x
  exact mean_sub (fun i => f (G i x)) (fun i => g (G i x))

omit [Fintype V] in
@[simp] theorem walk_zero : walk G 0 = 0 := by
  funext x
  simp [walk,mean]

omit [Fintype V] in
theorem relabel (e : B ≃ A) (f : V → ℚ) :
    walk (G ∘ e) f = walk G f := by
  funext x
  simp only [walk,mean,Function.comp_apply,Fintype.card_congr e]
  rw [Equiv.sum_comp e (fun i => f (G i x))]

def compose (J : Moves V B) : Moves V (A × B) :=
  fun i => (G i.1).trans (J i.2)

omit [Fintype V] in
theorem chain (J : Moves V B) (f : V → ℚ) :
    walk (compose G J) f = walk G (walk J f) := by
  funext x
  exact mean_pair (fun i => f (compose G J i x))

variable [Nonempty A]

theorem mass (f : V → ℚ) : (∑ x, walk G f x) = ∑ x, f x := by
  unfold walk
  rw [mean_sum (fun x i => f (G i x))]
  simp only [Equiv.sum_comp,mean_const]

theorem remains {f : V → ℚ} (h : balanced f) : balanced (walk G f) :=
  (mass G f).trans h

theorem contract (f : V → ℚ) : energy (walk G f) ≤ energy f := by
  refine (average_bound (fun i x => f (G i x))).trans ?_
  have eq (i : A) : energy (fun x => f (G i x)) = energy f :=
    Equiv.sum_comp (G i) (fun x => f x ^ 2)
  simp only [eq,mean_const,le_refl]

theorem walk_center (f : V → ℚ) : walk G (center f) = center (walk G f) := by
  funext x
  change mean ((fun i => f (G i x)) - (fun _ => mean f)) = walk G f x - mean (walk G f)
  rw [mean_sub,mean_const,show mean (walk G f) = mean f by rw [mean,mass]; rfl]
  rfl

end CubicHP.Mix
