module
public import TriAPX.ColoredHost
public import TriAPX.WeightCopies

/-! Each approximation to the single word recovers a sufficiently
good assignment on every level through the satisfiable prefix. -/
@[expose] public section
namespace TriAPX.Patch.GapParameters
variable (G : GapParameters) {v n t : ℕ}

def weights (t : ℕ) : Weights :=
  ⟨t,164*G.d*G.g,releaseRate (G.maxTag t),upperRate (G.maxTag t)⟩

variable (F : Formula v n) (live : 1 ≤ n) (sorted : F.Sorted) (level : Fin n → Fin t)
  {unit : ℕ} (bal : (G.weights t).Balanced level unit) (pos : 0 < unit)
  (j : Fin t) (a : Assignment v) (ok : ∀ i, level i ≤ j → (F i).trueAt a)
  (f : Fold (G.combined F live sorted level))
  (near : Approx f 1 (G.weights t).denom)

include bal pos ok near

theorem weightedLoss :
    164*G.d*G.g*(ceiling (G.combined F live sorted level)-f.score) <
      (fiberAt level j).card := by
  let W := G.weights t
  have size : n = W.total unit := W.balance level bal
  obtain ⟨iso,_,cap⟩ := G.inventory F live sorted level
  have upper : ceiling (G.combined F live sorted level) ≤ W.cap*W.total unit :=
    cap.trans (Nat.mul_le_mul_left _ size.le)
  have wit := G.cost F live sorted level a
  have cost := wit.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (W.rest level bal j F a ok)) _)
  have e : (fiberAt level j).card = W.size unit j := bal j
  rw [e]
  exact W.fromFold j pos upper iso (G.realize F live sorted level a) f cost near

theorem weighted (bound : F.Bounded G.d) (ind : F.Independent level) :
    G.g*(failures F (G.read F live sorted level f) ∩ fiberAt level j).card <
      (fiberAt level j).card := by
  by_contra! h
  exact (G.weightedLoss F live sorted level bal pos j a ok f near).not_ge
    (gap_arithmetic G.positive le_rfl h (G.simultaneous F live sorted level bound ind f j))

end TriAPX.Patch.GapParameters
