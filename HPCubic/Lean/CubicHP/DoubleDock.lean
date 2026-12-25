module

public import CubicHP.DoubleTrail

/-! The entrance and exit polylines of BRANCHES and SHIFT_DOUBLE.
The outer approach is always below the returning projection. -/
@[expose] public section
namespace CubicHP.Ratio.Double
open Weave

def shift (m : Bool) : ℤ := if m then 1 else 0

def dock (m : Bool) (z : ℤ) : Site := (-1-shift m,2-shift m,z)

def enter (m : Bool) (e i : ℕ) : Site :=
  if i = 0 then (0,0,0)
  else if i = 1 then (0,0,-1)
  else if i ≤ e/2 then (0,1,1-(i:ℤ))
  else if i < e then (-1,1,(i:ℤ)-e)
  else dock m (-1)

def leave (m : Bool) (b d i : ℕ) : Site :=
  if 2*i+3 ≤ b+d then dock m ((i:ℤ)-b)
  else if i+2 ≤ d then (-shift m,2-shift m,(d:ℤ)-2-i)
  else if i+1 = d then (0,1,0) else (1,1,0)

def Approach (p : Site) :=
  (X p = 0 ∧ Y p = 0 ∧ Z p ≤ 0) ∨
  ((X p = 0 ∨ X p = -1) ∧ Y p = 1 ∧ Z p < 0)

def Return (m : Bool) (p : Site) :=
  (X p = -1-shift m ∧ Y p = 2-shift m ∧ 0 < Z p) ∨
  (X p = -shift m ∧ Y p = 2-shift m ∧ 0 ≤ Z p) ∨
  ((X p = 0 ∨ X p = 1) ∧ Y p = 1 ∧ Z p = 0)

variable {e b d i : ℕ} {m dir : Bool} {p q : Site}

theorem distant (a : Approach p) (r : Return m q) : p ≠ q := by
  rintro rfl
  cases m <;> simp [Approach,Return,shift] at a r <;> omega

theorem enter_start (m : Bool) (e : ℕ) : enter m e 0 = (0,0,0) := rfl

theorem enter_end (m : Bool) (l : 4 ≤ e) : enter m e e = dock m (-1) := by
  unfold enter; split_ifs <;> first | rfl | omega

theorem enter_zone (m : Bool) (l : i < e) : Approach (enter m e i) := by
  unfold enter
  split_ifs <;> simp [Approach,X,Y,Z] <;> omega

theorem enter_inside (dir m : Bool) (l : i < e) :
    Home (enter m e i) ∨ Outside dir m true (enter m e i) := by
  have h := enter_zone m l
  generalize enter m e i = p at *
  rcases h with h|⟨h|h,u,w⟩
  · exact .inl ⟨h.1,.inl h.2.1,h.2.2⟩
  · exact .inl ⟨h,.inr u,w.le⟩
  right
  cases dir <;> cases m <;> constructor <;> simp [baseSum,h,u]

theorem enter_trail (m : Bool) (l : 4 ≤ e) (t : e%2 = 0) :
    Trail (enter m e) 0 e := by
  refine ⟨Nat.zero_le _,?_,?_⟩
  · intro i _ hi j _ hj eq
    unfold enter at eq
    split_ifs at eq <;> first | omega | simp [dock] at eq
    all_goals omega
  intro i _ h
  unfold enter
  split_ifs <;> try omega
  all_goals cases m <;> simp [dock,shift,Adj,dirs,Prod.mk_sub_mk] <;>
    first | contradiction | omega

theorem leave_start (m : Bool) (l : b+3 ≤ d) : leave m b d b = dock m 0 := by
  rw [leave,ite_eq_left (by omega),sub_self]

theorem leave_corner (m : Bool) (l : b+3 ≤ d) : leave m b d (d-1) = (0,1,0) := by
  unfold leave; split_ifs <;> first | rfl | omega

theorem leave_end (m : Bool) (l : b+3 ≤ d) : leave m b d d = (1,1,0) := by
  unfold leave; split_ifs <;> first | rfl | omega

theorem leave_zone (m : Bool) (l : b < i) : Return m (leave m b d i) := by
  unfold leave
  split_ifs <;> simp [Return,dock,X,Y,Z] <;> omega

theorem leave_inside (dir m : Bool) (_l : b < i) (r : i < d) :
    Home (leave m b d i) ∨ Outside dir m true (leave m b d i) := by
  unfold leave
  split_ifs
  · right
    cases dir <;> cases m <;> constructor <;> simp [baseSum,X,Y,Z,dock,shift]
  · right
    cases dir <;> cases m <;> constructor <;> simp [baseSum,X,Y,Z,shift]
  · left; exact ⟨rfl,.inr rfl,le_rfl⟩
  omega

theorem leave_trail (m : Bool) (l : b+3 ≤ d) (t : (d-b)%2 = 1) :
    Trail (leave m b d) b d := by
  refine ⟨by omega,?_,?_⟩
  · intro i a hi j c hj eq
    unfold leave at eq
    split_ifs at eq <;> try omega
    all_goals cases m <;> simp [dock,shift] at eq <;> omega
  intro i a h
  unfold leave
  split_ifs <;> try omega
  all_goals cases m <;> simp [dock,shift,Adj,dirs,Prod.mk_sub_mk] <;>
    first | rfl | omega

end CubicHP.Ratio.Double
