module
public import TriAPX.Rack

/-! Assemble two consecutive visits and the short join between them.
Verify the precise distance from the last H to the next first H. -/
@[expose] public section
namespace TriAPX.Slots
variable {k i : ℕ} {T : ℤ} (A : Rack k T)

theorem Short.prev (h : Short k i) : i-1 < 8*k := by have := h.lt; omega

namespace Rack
variable (h : Short k i)

theorem before : (A.visit (i-1) h.prev).Meets (A.join i h) := by
  have t := h.pos
  constructor
  · exact (A.ends h.prev).2.trans (h.direction (by have := A.pos; omega)).1.symm
  intro z x y
  rcases A.intersection h h.prev y x with ⟨_,e⟩|⟨e,_⟩
  · exact e.trans ((h.direction _).1.trans (A.ends h.prev).2.symm)
  omega

def initial := (A.visit (i-1) h.prev).append (A.join i h) (A.before h)

theorem after : (A.initial h).Meets (A.visit i h.lt) := by
  have t := h.pos
  unfold initial
  constructor
  · rw [Route.append_finish]
    exact (h.direction (by have := A.pos; omega)).2.trans (A.ends h.lt).1.symm
  intro z x y
  rw [Route.append_visits] at x
  rw [Route.append_finish]
  rcases x with a|a
  · have := A.different_visits h.prev h.lt a y
    omega
  rcases A.intersection h h.lt a y with ⟨e,_⟩|⟨_,e⟩
  · omega
  exact e

def linked := (A.initial h).append (A.visit i h.lt) (A.after h)

theorem short_span : (A.linked h).len < spanBudget k T := by
  have a := (A.unit _ h.prev).budget (rear k (i-1))
  have b := (A.unit _ h.lt).budget (rear k i)
  have c := h.budget (show 0 < 10*T by have := A.pos; omega)
  change 2*(A.join i h).len < spanBudget k T at c
  change 4*(A.visit _ h.prev).len < spanBudget k T at a
  change 4*(A.visit _ h.lt).len < spanBudget k T at b
  change (A.visit _ h.prev).len+(A.join i h).len+(A.visit _ h.lt).len < _
  omega

def gap := (A.unit _ h.prev).margin (rear k (i-1)) true + 1 + (A.join i h).len +
    (A.unit _ h.lt).margin (rear k i) false + 1

theorem gap_bounds : 3 ≤ A.gap h ∧ A.gap h < spanBudget k T := by
  let L := A.unit _ h.prev
  let R := A.unit _ h.lt
  have x := L.label
  have y := R.label
  have m := L.margin_pos (rear k (i-1)) true
  have m' := L.margin_pos (rear k (i-1)) false
  have n := R.margin_pos (rear k i) false
  have n' := R.margin_pos (rear k i) true
  have t := (A.join i h).nonneg
  have u := A.short_span h
  change (L.draw (rear k (i-1))).len+(A.join i h).len+(R.draw (rear k i)).len < _ at u
  rw [L.length,R.length,Strip.steps,Strip.steps] at u
  change 3 ≤ L.margin (rear k (i-1)) true+1+(A.join i h).len+R.margin (rear k i) false+1 ∧
    L.margin (rear k (i-1)) true+1+(A.join i h).len+R.margin (rear k i) false+1 < spanBudget k T
  omega

def firstH (j : ℕ) (a : j < 8*k) := (A.unit j a).margin (rear k j) false+1
def lastH (j : ℕ) (a : j < 8*k) :=
  (A.unit j a).margin (rear k j) false + Strip.steps (A.unit j a).j - 1

theorem timing : (A.initial h).len + A.firstH i h.lt - A.lastH (i-1) h.prev = A.gap h := by
  change ((A.unit _ h.prev).draw (rear k (i-1))).len+(A.join i h).len+_ - _ = _
  rw [Mount.length,firstH,lastH,gap]
  ring

end Rack
end TriAPX.Slots
