module

public import SquareFold.Interval

/-! A finite maximization primitive. Search over all eleven rules
and the two new endpoints and auxiliary ranks without materializing
a list of all rank quadruples. -/
@[expose] public section
namespace SquareFold.Circle.Search

variable {α β : Type} {n : ℕ}

def best (score : β → ℕ) (init : β) (xs : List α) (f : α → β) :=
  xs.foldl (fun b x => let y := f x; if score b < score y then y else b) init

theorem best_bound (score : β → ℕ) (init : β) (xs : List α) (f : α → β) :
    score init ≤ score (best score init xs f) ∧
    ∀ x ∈ xs, score (f x) ≤ score (best score init xs f) := by
  induction xs generalizing init with
  | nil => simp [best]
  | cons x xs ih =>
    let y := if score init < score (f x) then f x else init
    obtain ⟨a,b⟩ := ih y
    refine ⟨le_trans ?_ a,?_⟩
    · unfold y; split <;> omega
    intro u hu
    rcases List.mem_cons.mp hu with rfl|hu
    · refine le_trans ?_ a
      unfold y; split <;> omega
    exact b _ hu

def ranks (score : β → ℕ) (init : β) (f : Fin n → β) :=
  best score init (List.finRange n) f

theorem at_rank (score : β → ℕ) (init : β) (f : Fin n → β) (i : Fin n) :
    score (f i) ≤ score (ranks score init f) :=
  (best_bound score init _ f).2 i (List.mem_finRange _)

def rules : List Rule :=
  [.link,.low,.high,.swap,.right,.left,.hookL,.hookR,.both,.plusR,.plusL]

theorem covered (q : Rule) : q ∈ rules := by cases q <;> decide

def moves (X : Fin n → ℤ) (i j : Fin n)
    (score : β → ℕ) (init : β) (f : Move n → β) :=
  ranks score init fun x =>
    if X i < X x ∧ X x < X j then
      ranks score init fun y =>
        if X x < X y ∧ X y < X j then
          ranks score init fun u =>
            ranks score init fun v =>
              best score init rules fun q => f ⟨q,x,y,u,v⟩
        else init
    else init

theorem at_move (X : Fin n → ℤ) (i j : Fin n)
    (score : β → ℕ) (init : β) (f : Move n → β) (m : Move n) {r : Mask}
    (t : Test X i j r m) :
    score (f m) ≤ score (moves X i j score init f) := by
  unfold moves
  refine le_trans ?_ (at_rank _ _ _ m.x)
  rw [ite_eq_left (And.intro t.1 (t.2.1.trans t.2.2.1))]
  refine le_trans ?_ (at_rank _ _ _ m.y)
  rw [ite_eq_left (And.intro t.2.1 t.2.2.1)]
  refine le_trans ?_ (at_rank _ _ _ m.u)
  refine le_trans ?_ (at_rank _ _ _ m.v)
  exact (best_bound score init rules (fun q => f ⟨q,m.x,m.y,m.u,m.v⟩)).2 m.rule (covered m.rule)

end SquareFold.Circle.Search
