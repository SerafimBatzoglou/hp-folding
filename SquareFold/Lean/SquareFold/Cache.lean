module

public import SquareFold.Recurrence

/-! Store one table for each depth. Its indices are two ranks and two
bits. Only the path data need storage, since the check is a proof. -/
@[expose] public section
namespace SquareFold.Circle.Search

variable {α : Type} {n : ℕ} {X : Fin n → ℤ}

/-- Return a value containing the lookup function. Giving a function
as the bare return type would allow compiler arity expansion to move
table construction into every lookup. -/
structure Saved (β : Type) where
  get : β

@[noinline] def tab (f : Fin n → α) : Saved (Fin n → α) :=
  let a := Array.ofFn f
  ⟨fun i => a[i.val]'(by simp only [a,Array.size_ofFn]; exact i.isLt)⟩

theorem tab_eq (f : Fin n → α) : (tab f).get = f := by
  funext i
  unfold tab
  simp only [Array.getElem_ofFn]

@[noinline] def bits (f : Mask → α) : Saved (Mask → α) :=
  let tt := f (mask True True)
  let tf := f (mask True False)
  let ft := f (mask False True)
  let ff := f (mask False False)
  ⟨fun r =>
    if r.rays.left then (if r.rays.right then tt else tf)
    else (if r.rays.right then ft else ff)⟩

theorem bits_eq (f : Mask → α) : (bits f).get = f := by
  funext r
  obtain @⟨⟨a,b⟩,l,r⟩ := r
  cases l <;> cases r <;> rename_i h g
  all_goals
    first | have eq : a = True := propext (iff_true_intro h)
          | have eq : a = False := propext (iff_false_intro h)
    subst a
    first | have eq : b = True := propext (iff_true_intro g)
          | have eq : b = False := propext (iff_false_intro g)
    subst b
    rfl

def stored (t : Table X) : Saved (Fin n → Saved (Fin n → Saved (Mask → List (Move n)))) :=
  tab fun i => tab fun j => bits fun r => (t i j r).path

theorem stored_eq (t : Table X) (i j : Fin n) (r : Mask) :
    ((((stored t).get i).get j).get r) = (t i j r).path := by simp only [stored,tab_eq,bits_eq]

@[noinline] def cache (t : Table X) : Saved (Table X) :=
  let a := stored t
  ⟨fun i j r => ⟨((a.get i).get j).get r,by
    rw [show ((a.get i).get j).get r = _ from stored_eq t i j r]
    exact (t i j r).ok⟩⟩

theorem cache_eq (t : Table X) : (cache t).get = t := by
  funext i j r
  simp only [cache,stored_eq]

@[noinline] def solve (X : Fin n → ℤ) : ℕ → Saved (Table X)
  | 0 => ⟨stop X⟩
  | k+1 => cache (update (solve X k).get)

theorem solved (X : Fin n → ℤ) (k : ℕ) : Wins (solve X k).get k := by
  induction k with
  | zero => exact zero X
  | succ k ih => rw [solve,cache_eq]; exact improve ih

end SquareFold.Circle.Search
