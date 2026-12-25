module

public import SquareFold.Cache
public import SquareFold.Depth

/-! Select the best starting pair. Reduce the universal numerical
claim to finding any sufficiently valuable witness per instance. -/
@[expose] public section
namespace SquareFold.Circle.Search
variable {n : ℕ}

def report (i j : Fin n) : List (Move n) → Option (Plan n)
  | [] => none
  | m :: ms => some ⟨i,j,m,ms⟩

def anchored (g : Fin n → ℕ) (i : Fin n) :=
  let t := solve (tab (dist g i)).get ((n-2)/2)
  ranks (estimate g) none fun j => report i j (t.get i j fresh).path

def pick : Picker := fun _ g => ranks (estimate g) none (anchored g)

theorem report_bound (g : Fin n → ℕ) (i j : Fin n)
    (odd : dist g i j % 2 = 1)
    (m : Move n) (ms : List (Move n)) (p : Reply (dist g i) i j fresh)
    (le : merit (dist g i) i j (m::ms) ≤ p.score) :
    price (dist g i) i j (m::ms) + Rung.Layer.point (dist g j i) ≤
      estimate g (report i j p.path) := by
  obtain ⟨xs,h⟩ := p
  cases xs with
  | nil =>
    simp only [Reply.score,merit,List.isEmpty_nil,List.isEmpty_cons,
      Bool.false_eq_true,↓reduceIte] at le
    omega
  | cons u us =>
    have a : (Plan.mk i j u us).accepts g = true := by
      rw [Plan.accepts,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨odd,h⟩
    rw [report,estimate,ite_eq_left a]
    exact Nat.add_le_add_right (weak le) _

theorem dominates (g : Fin n → ℕ) (p : Plan n) (ok : p.accepts g = true) :
    p.value g ≤ estimate g (pick n g) := by
  rw [Plan.accepts,Bool.and_eq_true,decide_eq_true_eq] at ok
  have len := max_depth ok.2
  have win := solved (dist g p.first) ((n-2)/2) p.first p.last fresh p.moves len ok.2
  unfold pick
  refine le_trans ?_ (at_rank _ _ _ p.first)
  simp only [anchored]
  refine le_trans ?_ (at_rank _ _ _ p.last)
  rw [tab_eq]
  exact report_bound g p.first p.last ok.1 p.head p.rest _ win

/-- No running-time, machine or geometry claims are hidden in this
remaining finite problem. All four spacing symbols are explicit. -/
def Witnesses : Prop :=
  ∀ m j, eligible m j → ∀ n c g, valid (n := n) m j c g →
    (∀ i, g i ≤ 4) → ∃ p : Plan n, p.accepts g = true ∧ need m j (units g) ≤ p.value g

theorem coverage (h : Witnesses) : FiniteCoverage (prediction pick) := by
  intro m j hm n c g v b
  obtain ⟨p,a,t⟩ := h _ _ hm _ _ _ v b
  exact t.trans (dominates g p a)

theorem enough (h : Witnesses) : IntervalProof (interval pick) := sufficient (coverage h)

end SquareFold.Circle.Search
