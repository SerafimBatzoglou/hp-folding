module

public import CubicHP.IntervalWords

/-! A physical row has one interval between each two consecutive
retained markers of its parity. Slice boundaries are marker ranks. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval
noncomputable section
open Run Circle

def site (w : Word) (i : Bool) (a : ℕ) := bit w a = i.toNat
def ord (w : Word) (i : Bool) := tally (site w i)
def index (w : Word) (i : Bool) := tally.locate (site w i) (size w)

def atom (w : Word) (a b : ℕ) :=
  if b = a+1 then
    if Retain.stamp w b = Retain.stamp w a+2 then 0 else 10
  else
    cross (direct w a).toNat (Run.encode (Run.level (b-a-1)) (direct w (b-1))).val

def label (w : Word) (i : Bool) (q : ℕ) :=
  atom w (index w i q) (index w i (q+1))

def interval (w : Word) (i : Bool) (a b : ℕ) :=
  (List.range' a (b-a)).map (label w i)

def row (w : Word) (i j : Bool) : Stream :=
  let s := interval w i 0 (minority w-1)
  if j then turn s else s

def span (w : Word) (i : Bool) (a b : ℕ) :=
  interval w i (ord w i a) (ord w i b)

variable {w : Word} {i : Bool} {a b c : ℕ}

theorem count (w : Word) (i : Bool) : ord w i (size w) = minority w :=
  Retain.balance (p := i.toNat) (by cases i <;> decide) w

theorem length (w : Word) (i j : Bool) : (row w i j).length = minority w-1 := by
  cases j <;> simp [row,interval,turn]

theorem interval_add (w : Word) (i : Bool) (l : a ≤ b) (r : b ≤ c) :
    interval w i a c = interval w i a b ++ interval w i b c := by
  simp only [interval,← List.map_append]
  rw [show c-a = b-a+(c-b) by omega,← List.range'_append_1,Nat.add_sub_of_le l]

theorem span_add (w : Word) (i : Bool) (l : a ≤ b) (r : b ≤ c) :
    span w i a c = span w i a b ++ span w i b c :=
  interval_add w i (tally.mono (site w i) l) (tally.mono (site w i) r)

theorem embedded (l : a ≤ b) (r : b < size w) (t : site w i b) :
    ∃ u v, row w i false = u ++ span w i a b ++ v := by
  have d : ord w i b < ord w i (size w) := tally.before r t
  rw [count] at d
  have e : ord w i a ≤ ord w i b := tally.mono _ l
  refine ⟨interval w i 0 (ord w i a),interval w i (ord w i b) (minority w-1),?_⟩
  change interval w i 0 (minority w-1) = _
  rw [interval_add w i (Nat.zero_le (ord w i b)) (by omega),
    interval_add w i (Nat.zero_le _) e]
  rfl

theorem no_site (p : ℕ → Prop) (l : a ≤ b) (h : ∀ k, a ≤ k → k < b → ¬p k) :
    tally p b = tally p a := by
  induction b, l using Nat.le_induction with
  | base => rfl
  | succ k lk ih =>
    rw [tally.step,ite_eq_right (h k lk (by omega)),Nat.add_zero]
    exact ih fun _ x y => h _ x (by omega)

structure Edge (w : Word) (i : Bool) (a b : ℕ) : Prop where
  lt : a < b
  bound : b < size w
  first : site w i a
  last : site w i b
  gap : ∀ k, a < k → k < b → ¬site w i k

theorem Edge.succ (e : Edge w i a b) : ord w i b = ord w i a + 1 := by
  unfold ord
  rw [no_site _ (show a+1 ≤ b from e.lt) e.gap,tally.step,ite_eq_left e.first]

theorem Edge.word (e : Edge w i a b) : span w i a b = [atom w a b] := by
  have u : index w i (ord w i a) = a := tally.locate_tally (e.lt.trans e.bound) e.first
  have v : index w i (ord w i b) = b := tally.locate_tally e.bound e.last
  rw [span,interval,e.succ,Nat.add_sub_cancel_left,List.range'_one,List.map_singleton,
    label,u,← e.succ,v]

theorem site_index (l : a < minority w) (i : Bool) :
    index w i a < size w ∧ site w i (index w i a) ∧ ord w i (index w i a) = a :=
  tally.locate_spec (show a < ord w i (size w) by rw [count]; exact l)

theorem row_edge (l : a < minority w-1) (i : Bool) :
    Edge w i (index w i a) (index w i (a+1)) := by
  obtain ⟨_,e,x⟩ := site_index (by omega : a < minority w) i
  obtain ⟨b,f,y⟩ := site_index (by omega : a+1 < minority w) i
  refine ⟨?_,b,e,f,?_⟩
  · by_contra! h
    have t : ord w i (index w i (a+1)) ≤ ord w i (index w i a) := tally.mono _ h
    omega
  intro k u v g
  have t : ord w i (index w i a) < ord w i k := tally.before u e
  have z : ord w i k < ord w i (index w i (a+1)) := tally.before v g
  omega

end
end CubicHP.Ratio.Frontier.Interval
