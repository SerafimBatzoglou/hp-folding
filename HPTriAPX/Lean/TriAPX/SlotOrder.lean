module
public import TriAPX.Slots

/-! The slot permutation in backbone order. Each strip occurs twice.
The second appearances of each family run in reverse index order. -/
@[expose] public section
namespace TriAPX.Slots
variable {k i j : ℕ}

/-- Backbone indices for the first and second visit to sorted strip r. -/
def times (k r : ℕ) : ℕ × ℕ :=
  if r = 0 then (0,4*k-1)
  else if r ≤ k then (4*k+r-1,7*k-r)
  else if r < 2*k then (r-k,5*k-r-1)
  else if r < 3*k then (r-k,10*k-r-1)
  else (r-k,9*k-r-1)

def strip (k i : ℕ) :=
  if i = 0 then 0
  else if i < 3*k then k+i
  else if i < 4*k-1 then 5*k-1-i
  else if i < 4*k then 0
  else if i < 5*k then i+1-4*k
  else if i < 6*k then 9*k-1-i
  else if i < 7*k then 7*k-i
  else 10*k-1-i

def rear (k i : ℕ) : Bool := decide ((3*k ≤ i ∧ i < 4*k) ∨ 5*k ≤ i)

theorem in_range (h : i < 8*k) : strip k i < 4*k := by
  unfold strip
  split_ifs <;> omega

theorem lookup (h : i < 8*k) :
    (if rear k i then (times k (strip k i)).2 else (times k (strip k i)).1) = i := by
  simp only [rear,decide_eq_true_eq,strip]
  split_ifs <;> first | omega | (unfold times; split_ifs <;> simp only <;> omega)

theorem both {r : ℕ} (h : r < 4*k) :
    (times k r).1 < (times k r).2 ∧ (times k r).2 < 8*k ∧
    strip k (times k r).1 = r ∧ strip k (times k r).2 = r ∧
    rear k (times k r).1 = false ∧ rear k (times k r).2 = true := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> unfold times <;> split_ifs <;>
    simp only [rear,decide_eq_true_eq,decide_eq_false_iff_not,strip] <;>
    first | omega | (split_ifs <;> omega)

/-- Socket order is a,d,c,b in C,B and a,b,c,d in A,D.
The Boolean chooses the outgoing end of the visit. -/
def port (small back out : Bool) : ℕ :=
  if out then (if small = back then 1 else 3) else (if back then 2 else 0)

theorem port_lt (s b x : Bool) : port s b x < 4 := by
  cases s <;> cases b <;> cases x <;> decide +kernel

theorem port_inj (s b x c y : Bool) (h : port s b x = port s c y) : b = c ∧ x = y := by
  revert h
  cases s <;> cases b <;> cases x <;> cases c <;> cases y <;> decide +kernel

def arm (k i : ℕ) (out : Bool) :=
  slot k (strip k i) (port (decide (strip k i < 2*k)) (rear k i) out)

theorem arm_lt (h : i < 8*k) (x : Bool) : arm k i x < 16*k :=
  bound (in_range h) (port_lt ..)

theorem arm_inj (h : i < 8*k) (g : j < 8*k) {x y : Bool}
    (e : arm k i x = arm k j y) : i = j ∧ x = y := by
  obtain ⟨r,t⟩ := identify (in_range h) (in_range g) (port_lt ..) (port_lt ..) e
  rw [r] at t
  obtain ⟨b,z⟩ := port_inj _ _ _ _ _ t
  have a := lookup h
  rw [r,b,lookup g] at a
  exact ⟨a.symm,z⟩

end TriAPX.Slots
