module

public import CubicHP.TargetPrices

/-! If the nearest preceding target is a singleton, a new chunk
receives its reserve. A preceding free site or the shortest piece
ending in that singleton has only one primary, hence pays zero. -/
@[expose] public section
namespace CubicHP.Ratio.LocalPlan
noncomputable section
open Suffix Mixed

def policy (p : ℕ → Prop) (t : ℕ → ℕ) :=
  Double.choose p (price p) (decidePiece p t (price p))

def incoming (p : ℕ → Prop) (t : ℕ → ℕ) := Policy.input (policy p t) p

variable {r : Row} {i s n N loan : ℕ} {xs : Plan} {p : ℕ → Prop}

theorem Allowed.short (a : Allowed r i s n xs) (l : n ≤ 2)
    (b : ∀ k, i ≤ k → k < i+n → ¬ r.direct k) : value r i xs = 0 := by
  induction xs generalizing i n s with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨m,e,f⟩ := a
    cases x with
    | ordinary =>
      simp only [Action.width,Action.kept] at e f
      have h := ih f (by omega) (fun k u v => b k (by omega) (by omega))
      simp only [value,Action.gain,directPay,Action.width,ite_eq_right (b i le_rfl (by omega)),
        Nat.zero_add,h]
    | branch k q h =>
      have := k.bounds
      have := m.1
      have := m.2.1
      rw [Action.width] at e
      omega

theorem one_site (a : Piece p (prev p n) n) (w : Double.size p n = 1)
    (t : ℕ → ℕ) (u : ℕ) : (policy p t n u).payment = 0 := by
  have h : Double.size p n < 228 := by omega
  rw [policy,Double.choose,ite_eq_right (by omega),payment a h]
  let b := reserve (prev p n) n u
  have m := shape a h u
  have d : b ≤ 1 := m.loan_le
  refine Allowed.short (optimized _ _ _ _) (by omega) ?_
  intro k _ f
  change k < 0 + (Double.size p n + b) at f
  have klt : k < sites p (prev p n) n + b := by
    change k < Double.size p n + b
    omega
  rw [m.exact_sign t klt]
  intro bad
  have e : sites p (prev p n) n = 1 := w
  by_cases l : sites p (prev p n) n + b ≤ k+1
  · have x := bad.1
    rw [m.last l] at x
    omega
  have x := bad.2.1
  rw [m.at_zero (by change k ≤ b; omega),m.at_zero (by change k+1 ≤ b; omega)] at x
  omega

theorem prior_site (a : Piece p (prev p i) i) (z : singleton p i) :
    Double.size p i = 1 := by
  have g := a.counts
  have d := delta (p := p) a.lt.le
  unfold Double.size
  obtain ⟨j,x,y,f,h⟩ := z
  have e := a.lt
  by_cases k : j+1 < i
  · have w := h (i-1) (by omega) (by omega)
    have l := unit p (i-1)
    rw [ite_eq_left w,show i-1+1 = i by omega] at l
    have := prior (p := p) (i := i-1) (n := i) (by omega) (by omega)
    omega
  have c : j+1 = i := by omega
  have jpos : 0 < j := by
    by_contra! t
    have v := a.starts
    rw [show prev p i = j by omega] at v
    contradiction
  have t := unit p (j-1)
  rw [ite_eq_left (f.resolve_left (by omega)),show j-1+1 = j by omega] at t
  have r := unit p j
  rw [ite_eq_right y,c] at r
  have := prior (p := p) (i := j-1) (n := i) (by omega) (by omega)
  have := a.valid
  omega

theorem lends (a : Balanced p N) (l : i ≤ N) (z : singleton p i) (t : ℕ → ℕ) :
    state p (Policy.menu (policy p t)) i % 2 = 1 := by
  have b : 0 < i := by obtain ⟨_,g,_⟩ := z; omega
  have h := a.piece b l
  have k := prior_site h z
  rw [(h.update (Policy.menu (policy p t))).2]
  unfold Policy.menu Decision.code
  rw [ite_eq_left (one_site h k t _)]
  omega

theorem external (a : Balanced p N) (l : n ≤ N) (z : singleton p (prev p n))
    (m : prev p n + 1 < n) (t : ℕ → ℕ) :
    reserve (prev p n) n (incoming p t n) = 1 := by
  rw [reserve,ite_eq_left m]
  exact lends a (by omega) z t

end
end CubicHP.Ratio.LocalPlan
