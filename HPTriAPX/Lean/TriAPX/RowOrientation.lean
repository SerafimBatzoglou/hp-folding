module
public import TriAPX.RowNominal

/-! Increasing left-to-right time for either orientation of a row.
The near-to-far insert time is the reverse of the backbone time. -/
@[expose] public section
namespace TriAPX.RowClock
variable {w : Word}

def orient (f : Bool) (t : ℤ) := if f then -t else t
def stamp (f : Bool) (z : ℕ) (a : Idx w) := orient f ((z : ℤ)-a.val)
def enter (f : Bool) (z : ℕ) (u : LocalUnit w) := stamp f z (if f then u.lo else u.hi)
def leave (f : Bool) (z : ℕ) (u : LocalUnit w) := stamp f z (if f then u.hi else u.lo)

theorem rightward {f : Bool} {z : ℕ} {a b : Idx w} (h : stamp f z a < stamp f z b) :
    decide (a < b) = f := by
  cases f <;> simp only [stamp,orient,ite_true,Bool.false_eq_true,ite_false,decide_eq_true_eq,
    decide_eq_false_iff_not,Fin.lt_def] at * <;> omega

theorem travel {f : Bool} {z : ℕ} {a b : Idx w} (h : stamp f z a ≤ stamp f z b) :
    |(b.val : ℤ)-a.val| = stamp f z b-stamp f z a := by
  unfold stamp orient at *
  rw [abs_eq_max_neg]
  split_ifs at * <;> omega

theorem endpoints {f : Bool} {z : ℕ} {a b : Idx w} {u : LocalUnit w}
    (l : stamp f z a ≤ enter f z u) (r : leave f z u ≤ stamp f z b) :
    min a b ≤ u.lo ∧ u.hi ≤ max a b := by
  cases f <;> simp only [enter,leave,stamp,orient,Bool.false_eq_true,ite_false,ite_true,
    Fin.le_def,Fin.val_min,Fin.val_max] at * <;> omega

theorem disk {u : LocalUnit w} {z t d : ℕ}
    (l : u.lo.val + (t+d) = z) (r : u.hi.val + t = z) (f : Bool) :
    enter f z u = (if f then -((t : ℤ)+d) else (t : ℤ)) ∧
    leave f z u = (if f then -(t : ℤ) else (t : ℤ)+d) ∧
    (u.hi.val : ℤ)-u.lo.val = d := by
  cases f <;> simp only [enter,leave,stamp,orient,Bool.false_eq_true,ite_false,ite_true] <;> omega

theorem leads {p w T l x t : ℤ} {outer f : Bool} (pos : 4 ≤ w) (space : 2*w+10 ≤ T)
    (marker : p+3 ≤ t ∧ t ≤ p+2*w-5) (foot : l = if outer then x-w-10 else x+10)
    (dir : outer = !f) :
    |l-x| ≤ T ∧
      0 < orient f (if outer then p+2*w+9 else p-11) - orient f t ∧
      orient f (if outer then p+2*w+9 else p-11) - orient f t ≤ T := by
  subst outer
  rw [abs_eq_max_neg]
  cases f <;> simp only [orient,Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_false,
    ite_true] at * <;> omega

end TriAPX.RowClock
