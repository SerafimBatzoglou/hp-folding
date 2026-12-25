module
public import TriAPX.ValueGap

/-! The single-strip path of Section 4, with both external sockets.
The bottom visit is parameterized by step count from its left socket. -/
@[expose] public section
namespace TriAPX.Strip

def steps (j : ℤ) := 4*j+8

def lower (j i : ℤ) : Site :=
  if i ≤ 1 then (i-1,0)
  else if i ≤ 3 then (i-3,-1)
  else if i ≤ 4*j+5 then (i/2-1,-(i%2))
  else if i = 4*j+6 then (2*j+2,-1)
  else (i-(2*j+5),0)

def ink (j i : ℤ) :=
  i = 1 ∨ (4 ≤ i ∧ i ≤ 4*j+4 ∧ i%2 = 0) ∨ i = 4*j+7

variable {j i k : ℤ}

theorem sockets (h : 0 ≤ j) :
    lower j 0 = (-1,0) ∧ lower j (steps j) = (2*j+3,0) := by
  simp [lower,steps,Prod.ext_iff]
  split_ifs <;> simp <;> omega

theorem ink_reverse (h : 0 ≤ j) : ink j (steps j-i) ↔ ink j i := by
  unfold ink steps
  omega

theorem location (h : 0 ≤ j) (a : 0 ≤ i) (b : i ≤ steps j) :
    -1 ≤ (lower j i).1 ∧ (lower j i).1 ≤ 2*j+3 ∧
    (-1 = (lower j i).2 ∨ (lower j i).2 = 0) ∧
    (ink j i ↔ (lower j i).2 = 0 ∧ 0 ≤ (lower j i).1 ∧ (lower j i).1 ≤ 2*j+2) := by
  unfold steps at b
  unfold lower ink
  split_ifs <;> simp <;> omega

theorem simple (h : 0 ≤ j) (a : 0 ≤ i) (b : i ≤ steps j)
    (c : 0 ≤ k) (d : k ≤ steps j) (e : lower j i = lower j k) : i = k := by
  unfold steps at b d
  unfold lower at e
  split_ifs at e <;> simp only [Prod.mk.injEq] at e <;> omega

theorem next (h : 0 ≤ j) (a : 0 ≤ i) (b : i < steps j) : Adj (lower j i) (lower j (i+1)) := by
  unfold steps at b
  unfold lower
  split_ifs <;> simp [Adj,dirs] <;> omega

theorem filled (h : 0 ≤ j) (x : ℤ) (a : 0 ≤ x) (b : x ≤ 2*j+2) :
    ∃ i, 0 ≤ i ∧ i ≤ steps j ∧ ink j i ∧ lower j i = (x,0) := by
  rcases eq_or_lt_of_le a with e|e
  · exact ⟨1,by omega,by unfold steps; omega,Or.inl rfl,by rw [← e]; rfl⟩
  rcases eq_or_lt_of_le b with t|t
  · refine ⟨4*j+7,by omega,by unfold steps; omega,Or.inr (Or.inr rfl),?_⟩
    unfold lower
    split_ifs <;> simp <;> omega
  refine ⟨2*x+2,by omega,by unfold steps; omega,by unfold ink; omega,?_⟩
  unfold lower
  split_ifs <;> simp <;> omega

end TriAPX.Strip
