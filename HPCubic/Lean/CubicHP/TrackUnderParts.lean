module

public import CubicHP.TrackSplice

/-! Three portions of a two-gap underpass. The entrance stays
strictly below ground except at its origin. The middle hook runs
along the ground. The exit rises to the final center. -/
@[expose] public section
namespace CubicHP.Ratio.Slide.Board
open Weave Single

def descent (h i : ℕ) : Site :=
  if i < h/2 then (0,0,-(i:ℤ))
  else if i < h-1 then (0,1,(i:ℤ)+1-h)
  else (1,1,-1)

def ground (n j : ℕ) : Site :=
  let v := hook (n/2) j
  (1+X v,Y v,Z v)

def ascent (t d i : ℕ) : Site :=
  if i ≤ t+(d-t)/2 then (1,2,(t:ℤ)-i) else (2,2,(i:ℤ)-d)

variable {h n t d i j : ℕ}

theorem descent_run (l : 4 ≤ h) (r : h % 2 = 0) : Weave.Run (descent h) (h-1) := by
  constructor
  · intro i hi j hj
    unfold descent
    split_ifs <;> simp only [Prod.mk.injEq] <;> omega
  intro i hi
  unfold descent
  split_ifs <;> first | omega | simp [Adj,dirs,Prod.mk_sub_mk]
  all_goals omega

theorem descent_space (u : i < h) :
    Slab 2 true (descent h i) ∧ Y (descent h i) ≤ 1 ∧
    (Z (descent h i) < 0 ∨ Y (descent h i) = 0) := by
  unfold descent
  split_ifs <;> refine ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩ <;> simp [X,Y,Z] <;> omega

theorem ground_space (u : j ≤ n) :
    Slab 2 true (ground n j) ∧ X (ground n j) ≤ 1 ∧
    1 ≤ Y (ground n j) ∧ Z (ground n j) = 0 := by
  have l := hook_ground (n/2) j
  refine ⟨?_,?_,l.2,l.1⟩
  · unfold ground hook
    split_ifs <;> constructor <;> simp [X,Y,Z] <;> omega
  unfold ground hook
  split_ifs <;> simp [X] <;> omega

theorem ground_corner (n : ℕ) : ground n 0 = (1,2,0) := by rw [ground,hook_first]; rfl

theorem ground_start (e : n%2=1) : ground n n = diag 1 := by
  have u := hook_corner (n/2)
  rw [show 2*(n/2)+1=n by omega] at u
  rw [ground,u]; rfl

theorem ground_simple (a : i ≤ n) (b : j ≤ n) (e : ground n i = ground n j) : i = j := by
  apply hook_simple (h := n/2) (by omega) (by omega)
  simp [ground,X,Y,Z] at e
  exact Prod.ext e.1 e.2

theorem ground_adj (u : j < n) : Adj (ground n (j+1)) (ground n j) := by
  have m := adj_symm (hook_step (h := n/2) (j := j) (by omega))
  have eq : ground n j - ground n (j+1) = hook (n/2) j - hook (n/2) (j+1) := by
    ext <;> simp [ground,X,Y,Z]
  unfold Adj
  rwa [eq]

theorem ascent_space (l : t < i) (r : i ≤ d) :
    Slab 2 true (ascent t d i) ∧ Y (ascent t d i) = 2 ∧
    (Z (ascent t d i) < 0 ∨ X (ascent t d i) = 2) := by
  unfold ascent
  split <;> refine ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩ <;> simp [X,Y,Z] <;> omega

theorem ascent_simple (e : ascent t d i = ascent t d j) : i = j := by
  unfold ascent at e
  split_ifs at e <;> simp only [Prod.mk.injEq] at e <;> omega

theorem ascent_adj (u : t+3 ≤ d) (z : (d-t)%2=1) :
    Adj (ascent t d i) (ascent t d (i+1)) := by
  unfold ascent
  split_ifs <;> first | omega | simp [Adj,dirs,Prod.mk_sub_mk]
  omega

end CubicHP.Ratio.Slide.Board
