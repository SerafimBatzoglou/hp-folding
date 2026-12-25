module
public import TriAPX.BinaryInstance

/-! The reduction convention follows the pinned Machine.Maps, with
the objective changed to unrestricted triangular HP folding. -/
@[expose] public section
namespace TriAPX.Binary
open CubicHP.Machine CubicHP.BinarySource CubicHP.Ratios NPComplete.CookLevin

def hp (s : Candidate) := instanceOf (word s)

@[simp] theorem bits_word (s : Candidate) : bits (word s) = s := by
  induction s with
  | nil => rfl
  | cons u s ih =>
    have base : (if (if u = 1 then Letter.H else .P) = .H then 1 else 0 : Fin 2) = u :=
      by decide +revert
    exact congrArg₂ List.cons base ih

@[simp] theorem length (w : Word) : (bits w).length = w.length := List.length_map _

theorem size_bound (s : Candidate) : Bounded (hp s) (3*(s.length-1)) := by
  have h : (word s).length = s.length := List.length_map _
  rw [← h]
  exact bounded _

structure Maps (T : Task) where
  ratio : Factor ≃o Factor
  target : Factor → T.Input → Candidate
  solution : Factor → T.Input → Candidate → Candidate

namespace Maps
variable {T : Task} (F : Maps T)

structure Correct : Prop where
  feasible : ∀ r x y, (hp (F.target r x)).feasible y = true →
    T.feasible x.val (F.solution r x y) = true
  close : ∀ r x y, meets (hp (F.target r x)) (F.ratio r) y →
    meets (T.instanceAt x (F.solution r x y)) r (F.solution r x y)

structure Effective : Prop where
  ratio : Computes request request F.ratio
  inverse : Computes request request F.ratio.symm
  target : Computes (fun z : Factor × T.Input => pairBits (request z.1) (T.enc z.2))
    binary (fun z => F.target z.1 z.2)
  solution : Computes (fun z : Factor × T.Query => pairBits (request z.1) (T.pair z.2))
    binary (fun z => F.solution z.1 z.2.1 z.2.2)
  target_time : ∀ r, Poly T.enc binary (F.target r)
  solution_time : ∀ r, Poly T.pair binary (fun z => F.solution r z.1 z.2)

end Maps

def APXHard : Prop :=
  ∀ T : Task, T.Approximation → ∃ F : Maps T, F.Correct ∧ F.Effective

end TriAPX.Binary
