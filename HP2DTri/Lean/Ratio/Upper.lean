module
public import Ratio.Direct

/-! Executable upper bound for every nonempty flag word. For the concrete
leaves, both comparisons in (2) are enabled. -/
@[expose] public section
namespace Ratio

def leastCost (p : ℕ) (a : Costs) (fallback : ℕ) : ℕ :=
  a.foldr (fun x b => min b (max x.1 ((p : ℤ) - x.2).toNat)) fallback

theorem leastCost_le {p f : ℕ} {a : Costs} {x : ℕ × ℤ} (h : x ∈ a) :
    leastCost p a f ≤ max x.1 ((p : ℤ) - x.2).toNat := by
  induction a with
  | nil => contradiction
  | cons y ys ih =>
    simp only [leastCost,List.foldr_cons]
    rcases List.mem_cons.mp h with rfl|m
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (ih m)

theorem leastCost_pass (h p : ℕ) :
    costTest table h p (leastCost p (table h) (3*h)) = true := by
  apply List.all_eq_true.mpr
  intro x hx
  have := leastCost_le (p := p) (f := 3*h) hx
  simp only [Bool.or_eq_true,decide_eq_true_eq]
  omega

def ceiling (w : Flags) : ℕ :=
  (budget w + 7 - left w - right w).toNat / 2

def portCap (w : Flags) : ℕ :=
  let h := w.length + 1
  3*h - zeros w - leastCost (demand w) (table h) (3*h)

def upper (w : Flags) : ℕ :=
  if w.length + 1 ≤ 35 then min (ceiling w) (portCap w) else ceiling w

theorem Fold.ceiling_bound {l r : ℕ} {ns : List ℕ} (f : Fold (spell l ns r)) :
    f.score ≤ ceiling (ns.map flag) := by
  cases ns with
  | nil => rw [f.small (by simp)]; omega
  | cons n ns =>
    have := f.conflict_gaps
    unfold ceiling
    omega

theorem Fold.port_bound {l r : ℕ} {ns : List ℕ} (f : Fold (spell l ns r))
    (h : ns.length + 1 ≤ 35) : f.score ≤ portCap (ns.map flag) := by
  have := f.component_cap _ (charge35 h (leastCost_pass _ _))
  simp only [portCap,List.length_map]
  omega

theorem Fold.upper_bound {l r : ℕ} {ns : List ℕ} (f : Fold (spell l ns r)) :
    f.score ≤ upper (ns.map flag) := by
  unfold upper
  split
  · rename_i h
    rw [List.length_map] at h
    exact le_min f.ceiling_bound (f.port_bound h)
  · exact f.ceiling_bound

end Ratio
