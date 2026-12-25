module
public import TriAPX.PlacedStrips

/-! An end-to-end instance for every positive label. Join the right
sockets vertically and extend both left sockets by straight polar tails. -/
@[expose] public section
namespace TriAPX.Strip

def side (j i : ℤ) := walk j true false i

def whole (j i : ℤ) : Site :=
  if i < 0 then (i-1,0)
  else if i ≤ steps j then lower j i
  else if i ≤ 2*steps j+1 then side j (i-steps j-1)
  else (2*steps j-i,1)

variable {j i k : ℤ}

theorem side_range (h : 0 ≤ j) (a : 0 ≤ i) (b : i ≤ steps j) :
    -1 ≤ (side j i).1 ∧ (1 = (side j i).2 ∨ (side j i).2 = 2) := by
  obtain ⟨_,p,q,_⟩ := location h a b
  simp only [side,walk,turn,clock,ite_true,Bool.false_eq_true,ite_false]
  omega

theorem side_ends (h : 0 ≤ j) :
    side j 0 = (2*j+3,1) ∧ side j (steps j) = (-1,1) := by
  simp [side,walk,turn,clock,(sockets h).1,(sockets h).2]
  omega

theorem whole_edge (h : 0 ≤ j) (i : ℤ) : Adj (whole j i) (whole j (i+1)) := by
  have t : 0 < steps j := by unfold steps; omega
  by_cases a : i < -1
  · simp [whole,show i < 0 by omega,show i+1 < 0 by omega,Adj,dirs]
  by_cases b : i = -1
  · subst i
    simp [whole,(sockets h).1,t.le,Adj,dirs]
  by_cases c : i < steps j
  · rw [whole,whole,ite_eq_right (by omega),ite_eq_left (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]
    exact next h (by omega) c
  by_cases d : i = steps j
  · subst i
    have u : steps j+1 ≤ 2*steps j+1 := by omega
    simp [whole,not_lt.mpr t.le,show ¬steps j+1 < 0 by omega,u,(sockets h).2,(side_ends h).1,
      Adj,dirs]
  by_cases e : i < 2*steps j+1
  · unfold whole
    split_ifs <;> try omega
    rw [show i+1-steps j-1 = i-steps j-1+1 by omega]
    exact edge true false h (by omega) (by omega)
  by_cases z : i = 2*steps j+1
  · subst i
    unfold whole
    split_ifs <;> try omega
    rw [show 2*steps j+1-steps j-1 = steps j by omega,(side_ends h).2]
    simp [Adj,dirs]
    omega
  unfold whole
  split_ifs <;> try omega
  simp [Adj,dirs]

theorem whole_simple (h : 0 ≤ j) : Function.Injective (whole j) := by
  have reg (i : ℤ) : (0 ≤ i → i ≤ steps j → -1 ≤ (lower j i).1 ∧
      (-1 = (lower j i).2 ∨ (lower j i).2 = 0)) ∧
      (steps j < i → i ≤ 2*steps j+1 → -1 ≤ (side j (i-steps j-1)).1 ∧
      (1 = (side j (i-steps j-1)).2 ∨ (side j (i-steps j-1)).2 = 2)) :=
    ⟨fun a b => ⟨(location h a b).1,(location h a b).2.2.1⟩,
     fun _ _ => side_range h (by omega) (by omega)⟩
  intro i k e
  have r := reg i
  have s := reg k
  have x := congrArg Prod.fst e
  have y := congrArg Prod.snd e
  unfold whole at x y e
  split_ifs at x y e <;> try omega
  · exact simple h (by omega) (by omega) (by omega) (by omega) e
  have := self_avoid true false h (by omega) (by omega) (by omega) (by omega) e
  omega

end TriAPX.Strip
