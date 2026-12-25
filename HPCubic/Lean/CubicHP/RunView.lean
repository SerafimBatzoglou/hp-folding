module

public import CubicHP.RunOrder

/-! Every full pair defines a piece of each of the four row lines.
The finite checks include all length classes and direct bits. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Run

def view (q : Quad Stream) (rev i j : Bool) : Stream :=
  let back := if rev then !j else j
  if i = rev then (if back then q.b.reverse else q.a)
  else (if back then q.d.reverse else q.c)

def Cell.raw (c : Cell) := chunk c.enter.toNat c.pair

def Cell.line (c : Cell) (i j : Bool) := view c.raw false i j

set_option maxHeartbeats 2000000 in
theorem Cell.reverse (c : Cell) (i j : Bool) :
    view c.swap.raw true i j = c.line i j := by
  have h : ∀ (a b : Fin 3) (x y z i j : Bool),
      let t : Cell := ⟨a,b,x,y,z⟩
      view t.swap.raw true i j = t.line i j := by decide +kernel
  exact h c.a c.b c.enter c.mid c.exit i j

theorem view_cat (a b : Quad Stream) (rev i j : Bool) :
    view (cat a b) rev i j =
      if rev = j then view a rev i j ++ view b rev i j
      else view b rev i j ++ view a rev i j := by
  cases rev <;> cases i <;> cases j <;> simp [view,cat]

theorem order_cons {α : Type} (x : α) (xs : List α) (r : Bool) :
    order r (x::xs) = if r then (order r xs) ++ [x] else x::order r xs := by
  cases r <;> simp [order]

theorem order_twice {α : Type} (xs : List α) (r j : Bool) :
    order (decide (r ≠ j)) (order r xs) = order j xs := by
  cases r <;> cases j <;> simp [order]

noncomputable section

def letters (w : Word) (i j : Bool) (k : ℕ) := (cell w k).line i j

def lines (w : Word) : Lines :=
  fun i j => (order j (sorted (interior w))).flatMap (letters w i j)

def runs (w : Word) (rev : Bool) (ks : List ℕ) :=
  ks.map fun k => (face w rev k).pair

variable {w : Word} {rev : Bool} {k d : ℕ}

theorem view_pair (h : flag w rev k d) (i j : Bool) :
    view (chunk d (face w rev k).pair) rev i j = letters w i j k := by
  have eq : chunk d (face w rev k).pair = (face w rev k).raw := by
    simp only [Cell.raw,chunk,cross,h.1]
    have e : (face w rev k).enter.toNat < 2 := by cases (face w rev k).enter <;> decide
    rw [Nat.mod_eq_of_lt e]
  rw [eq]
  cases rev
  · rfl
  exact (cell w k).reverse i j

end
end CubicHP.Ratio.Frontier.Run
