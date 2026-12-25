module
public import Ratio.Conflict
public import Ratio.Gaps

/-! Compute the conflict ledger through a gap of arbitrary length. -/
@[expose] public section
namespace Ratio
open Letter

def cost (w : Word) : ℤ :=
  6 * (w.count H : ℤ) + (centers (steps cross w)).card -
    2 * (steps joined w).card - 2 * (steps cross w).card

def tip (w : Word) : ℤ := if 0 ∈ steps cross w then 1 else 0

theorem tip_le (w : Word) : tip w ≤ 1 := by unfold tip; split <;> decide
theorem tip_ge (w : Word) : 0 ≤ tip w := by unfold tip; split <;> decide

theorem cost_head (a b : Letter) (w : Word) : cost (a::b::w) = cost (b::w) +
    (if a = H then 6 else 0) - (if joined a b then 2 else 0) +
    (if cross a b then tip (b::w) - 2 else 0) := by
  unfold cost tip
  rw [centers_card, steps_card, steps_card, List.count_cons]
  cases a <;> cases b <;> simp [cross,joined] <;> (try split) <;> omega

theorem cost_pp (n : ℕ) (w : Word) : cost (polar (n+1) w) = cost (P::w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change cost (P::P::polar n w) = _
    rw [cost_head]
    simpa [joined,cross,polar] using ih

theorem cost_prefix (l : ℕ) (w : Word) : cost (polar l (H::w)) ≤ cost (H::w) := by
  cases l with
  | zero => exact le_rfl
  | succ l =>
    rw [cost_pp,cost_head]
    simp only [joined,cross]
    simp
    have := tip_le (H::w)
    omega

theorem cost_gap (n : ℕ) (w : Word) :
    cost (H :: polar n (H::w)) + left [flag n] =
      cost (H::w) + (if n = 0 then 4 else price (flag n) true + tip (H::w)) := by
  cases n with
  | zero =>
    rw [polar,cost_head]
    simp [cross,joined,left,tag,flag]
    omega
  | succ n =>
    rw [polar,cost_head]
    have pc : cost (P::polar n (H::w)) = cost (P::H::w) := cost_pp n (H::w)
    rw [pc,cost_head P H]
    cases n <;> simp [cross,joined,flag,left,tag,price,polar,tip,mem_steps] <;> omega

theorem cost_alone (r : ℕ) : cost (H :: polar r []) + tip (H :: polar r []) ≤ 6 := by
  cases r with
  | zero => decide +kernel
  | succ n =>
    rw [polar,cost_head]
    have hp : cost (P :: polar n []) = 0 :=
      (cost_pp n []).trans (by decide +kernel)
    have ht := tip_le (H::P::polar n [])
    have hq := tip_le (P::polar n [])
    rw [hp]
    simp [cross,joined]
    omega

theorem tip_gap (n : ℕ) (w : Word) :
    tip (H :: polar n (H :: w)) = left [flag n] := by
  cases n with
  | zero => simp [tip,mem_steps,cross,polar,left,tag,flag]
  | succ n => cases n <;> simp [tip,mem_steps,cross,polar,left,tag,flag]

theorem cost_core (ns : List ℕ) (r : ℕ) :
    cost (H::after ns r) + tip (H::after ns r) + right (ns.map flag) ≤
      budget (ns.map flag) + (if ns = [] then 6 else 7) := by
  induction ns with
  | nil => simpa [after,right,budget] using cost_alone r
  | cons n ns ih =>
    rw [after,tip_gap,cost_gap,List.map_cons,budget]
    cases ns with
    | nil =>
      simp only [List.map_nil,right,budget,↓reduceIte,List.cons_ne_nil] at *
      have := tip_ge (H::after [] r)
      cases n with
      | zero => simp [tag,price,flag,left]; omega
      | succ n => cases n <;> simp [tag,price,flag,left] <;> omega
    | cons k t =>
      simp only [List.map_cons,right,List.cons_ne_nil,↓reduceIte] at *
      have e : tip (H :: after (k::t) r) = left [flag k] := tip_gap k _
      have a : price (flag n) (tag (flag k :: t.map flag)) + left [flag k] =
          if n = 0 then 4 else price (flag n) true + left [flag k] := by
        cases n with
        | zero => cases flag k <;> simp [flag,price,left,tag]
        | succ n => cases n <;> simp [flag,price]
      rw [e]
      omega

/-- Equation (1) of T13, applied directly to the fold with both tails. -/
theorem Fold.conflict_gaps {l n r : ℕ} {ns : List ℕ}
    (f : Fold (spell l (n::ns) r)) :
    2 * (f.score : ℤ) + left ((n::ns).map flag) + right ((n::ns).map flag) ≤
      budget ((n::ns).map flag) + 7 := by
  have raw : 2 * (f.score : ℤ) ≤ cost (spell l (n::ns) r) := by
    have := f.conflict
    unfold cost
    omega
  have cut := raw.trans (cost_prefix l (after (n::ns) r))
  have b := cost_core (n::ns) r
  rw [show tip (H :: after (n::ns) r) = left [flag n] from tip_gap n _] at b
  have e : left ((n::ns).map flag) = left [flag n] := by
    rw [List.map_cons]
    cases flag n <;> rfl
  rw [e]
  simp only [List.cons_ne_nil,↓reduceIte] at b
  omega

end Ratio
