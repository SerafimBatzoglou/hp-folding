module

public import SquareFold.Small
public import SquareFold.Spacing

/-! Reduction from arbitrary words to the exact populations and score
tests for the universal interval calculation. -/
@[expose] public section
namespace SquareFold.Circle
open SquareHP
variable {w : Word}

def sample (w : Word) (m j : ℕ) :=
  first (side w (smallColor w)) m ∪ first (side w (!smallColor w)) (m+j)

theorem sample_sub (w : Word) (m j : ℕ) : sample w m j ⊆ hs w := by
  rw [← split_side w (smallColor w)]
  exact Finset.union_subset_union (first_sub _ _) (first_sub _ _)

theorem sample_counts {m j : ℕ} (h : m ≤ lo w) (g : m+j ≤ hi w) :
    (sample w m j).card = 2*m+j ∧
    ((sample w m j).filter fun i => evenIdx i = smallColor w).card = m := by
  let b := smallColor w
  let X := first (side w b) m
  let Y := first (side w (!b)) (m+j)
  have dx : X ⊆ side w b := first_sub _ _
  have dy : Y ⊆ side w (!b) := first_sub _ _
  have dis := (disjoint_side w b).mono dx dy
  have cx : X.card = m := first_card _ (by rw [small_card]; exact h)
  have cy : Y.card = m+j := first_card _ (by rw [other_card]; exact g)
  constructor
  · change (X ∪ Y).card = _
    rw [Finset.card_union_of_disjoint dis,cx,cy]
    omega
  · change ((X ∪ Y).filter fun i => evenIdx i = b).card = _
    rw [Finset.filter_union,Finset.filter_true_of_mem (fun i hi => (mem_side.mp (dx hi)).2),
      Finset.filter_false_of_mem,Finset.union_empty,cx]
    intro i hi
    rw [(mem_side.mp (dy hi)).2]
    cases b <;> decide

def code (s : Finset (Idx w)) (i : Fin s.card) : Bool :=
  decide (color s i = smallColor w)

theorem code_count (s : Finset (Idx w)) :
    (Finset.univ.filter fun i => code s i = true).card =
      (s.filter fun i => evenIdx i = smallColor w).card := by
  apply Finset.card_bij (fun i _ => index s i)
  · intro i hi
    have e := (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨mem s i,of_decide_eq_true e⟩
  · intro i _ j _ e
    exact (index s).injective e
  · intro a ha
    obtain ⟨ha,he⟩ := Finset.mem_filter.mp ha
    have g : a ∈ Set.range (index s) := by
      rw [index,Finset.range_orderEmbOfFin]
      exact ha
    obtain ⟨i,rfl⟩ := g
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,decide_eq_true he⟩,rfl⟩

def eligible (m j : ℕ) : Prop :=
  3 ≤ m ∧ m ≤ 26 ∧ j ≤ 2 ∧ (7 ≤ m → j = 0)

def units {n : ℕ} (g : Fin n → ℕ) := (Finset.univ.filter fun i => g i = 1).card

/-- A sufficient abstract domain. There is no upper bound on gap sizes. -/
def valid {n : ℕ} (m j : ℕ) (c : Fin n → Bool) (g : Fin n → ℕ) : Prop :=
  n = 2*m+j ∧ (Finset.univ.filter fun i => c i = true).card = m ∧
  (∀ i, 0 < g i) ∧ (∀ i, g i % 2 = 0 ↔ c i = c (next i)) ∧ units g < n

theorem valid_sample {m j : ℕ} (l : 3 ≤ m) (h : m ≤ lo w) (g : m+j ≤ hi w) :
    valid m j (code (sample w m j)) (gap (sample w m j)) := by
  obtain ⟨hn,hx⟩ := sample_counts h g
  refine ⟨hn,(code_count _).trans hx,positive,?_,not_all (by omega)⟩
  intro i
  rw [gap_parity,code,code,decide_eq_decide]
  cases color (sample w m j) i <;> cases color (sample w m j) (next i) <;>
    cases smallColor w <;> simp

def need (m j u : ℕ) :=
  if m ≤ 6 ∧ j < 2 then (3*adjusted m j u + 7)/8 else rungTarget m

abbrev Bound := (n : ℕ) → (Fin n → Bool) → (Fin n → ℕ) → ℕ

/-- Numerical obligation. It is enough to verify the abstract circular
list, with a score correction only on the nearly balanced small words. -/
def Coverage (b : Bound) : Prop :=
  ∀ m j, eligible m j → ∀ n c g, valid (n := n) m j c g → need m j (units g) ≤ b n c g

/-- Geometric obligation. Realizing the bound in the original word has
to draw all letters, including those not present in the circular sample. -/
def Realizes (b : Bound) (p : (w : Word) → Fold w) : Prop :=
  ∀ w m j, eligible m j → m ≤ lo w → m+j ≤ hi w →
    let s := sample w m j
    b s.card (code s) (gap s) ≤ (p w).score

theorem interval_of_coverage {b : Bound} {p : (w : Word) → Fold w}
    (cover : Coverage b) (draw : Realizes b p) : IntervalProof p := by
  have hit (w : Word) (m j : ℕ) (r : eligible m j) (h : m ≤ lo w) (g : m+j ≤ hi w) :
      need m j (marks (sample w m j)).card ≤ (p w).score :=
    (cover _ _ r _ _ _ (valid_sample r.1 h g)).trans (draw w m j r h g)
  refine ⟨?_,?_,?_⟩
  · intro w a d e f
    let j := hi w-lo w
    have ord : lo w ≤ hi w := min_le_max
    have eq : hi w = lo w+j := by unfold j; omega
    have h := hit w (lo w) j (by unfold eligible; omega) le_rfl eq.ge
    rw [need,ite_eq_left (by omega)] at h
    exact adjusted_target f _ eq (marks_le (sample_sub w _ _)) h
  · intro w a d e
    have h := hit w (lo w) 2 (by unfold eligible; omega) le_rfl e
    rw [need,ite_eq_right (by omega)] at h
    exact h
  · intro w a
    have ord : lo w ≤ hi w := min_le_max
    have h := hit w (min (lo w) 26) 0 (by unfold eligible; omega) (by omega) (by omega)
    rw [need,ite_eq_right (by omega)] at h
    exact h

end SquareFold.Circle
