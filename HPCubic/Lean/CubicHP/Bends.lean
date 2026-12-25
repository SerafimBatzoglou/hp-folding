module

public import CubicHP.Weave

/-! The two upper turns and the two lower links with arbitrary legal lengths. -/
@[expose] public section
namespace CubicHP.Ratio.Weave

abbrev Line := ℕ → Site

structure Run (f : Line) (d : ℕ) : Prop where
  simple : ∀ i ≤ d, ∀ j ≤ d, f i = f j → i = j
  step : ∀ i < d, Adj (f i) (f (i+1))

variable {n d i j : ℕ} {b : Bool}

/-- Both lower links go from right to left. Only their heights differ. -/
def link (z : ℤ) (d j : ℕ) : Site :=
  if j ≤ d/2 then (1,-(j:ℤ),z) else (0,(j:ℤ)-d,z)

theorem link_run (z : ℤ) (h : d%2 = 1) : Run (link z d) d := by
  constructor
  · intro i hi j hj
    unfold link
    split_ifs <;> simp only [Prod.mk.injEq] <;> omega
  intro i hi
  unfold link
  split_ifs <;> simp [Adj,dirs,Prod.mk_sub_mk] <;> omega

@[simp] theorem link_first (z : ℤ) (d : ℕ) : link z d 0 = (1,0,z) := by
  simp [link]

theorem link_last (z : ℤ) (h : d%2 = 1) : link z d d = (0,0,z) := by
  simp [link,show ¬ d ≤ d/2 by omega]

theorem link_mem (z : ℤ) (u : 0 < i) (v : i < d) :
    Lower (link z d i) ∧ Z (link z d i) = z := by
  unfold link
  split <;> simp [Lower,X,Y,Z] <;> omega

/-- Stretch the AC' turn in y, the BD turn in x. The last six steps
on BD include a detour over AC' at height two. -/
def ac (t : ℤ) (s j : ℕ) : Site :=
  if j ≤ s then (t,t+j,0)
  else if j ≤ 2*s then (t+1,t+2*(s:ℤ)+1-j,0)
  else if j = 2*s+1 then (t+1,t+1,1)
  else (t+1,t,1)

def bd (t : ℤ) (s j : ℕ) : Site :=
  if j ≤ s then (t+1+j,t,0)
  else if j ≤ 2*s then (t+2+2*(s:ℤ)-j,t+1,0)
  else if j = 2*s+1 then (t+2,t+1,1)
  else if j = 2*s+2 then (t+2,t+1,2)
  else if j = 2*s+3 then (t+1,t+1,2)
  else if j = 2*s+4 then (t,t+1,2)
  else if j = 2*s+5 then (t,t+1,1)
  else (t,t,1)

def turn (n : ℕ) (b : Bool) (d : ℕ) : Line :=
  if b then bd (top n) ((d-6)/2) else ac (top n) ((d-2)/2)

theorem ac_run (t : ℤ) {s : ℕ} (h : 0 < s) : Run (ac t s) (2*s+2) := by
  constructor
  · intro i hi j hj
    unfold ac
    split_ifs <;> simp only [Prod.mk.injEq] <;> omega
  intro i hi
  unfold ac
  split_ifs <;> first | omega | simp [Adj,dirs,Prod.mk_sub_mk]
  all_goals omega

set_option maxHeartbeats 1000000 in
theorem bd_run (t : ℤ) {s : ℕ} (h : 0 < s) : Run (bd t s) (2*s+6) := by
  constructor
  · intro i hi j hj
    unfold bd
    split_ifs <;> simp only [Prod.mk.injEq] <;> omega
  intro i hi
  unfold bd
  split_ifs <;> first | omega | simp [Adj,dirs,Prod.mk_sub_mk]
  all_goals first | rfl | omega

theorem turn_run (n : ℕ) (b : Bool) (m : 8 ≤ d) (h : d%2 = 0) : Run (turn n b d) d := by
  unfold turn
  split
  · have q := bd_run (top n) (s := (d-6)/2) (by omega)
    rwa [show 2*((d-6)/2)+6 = d by omega] at q
  have q := ac_run (top n) (s := (d-2)/2) (by omega)
  rwa [show 2*((d-2)/2)+2 = d by omega] at q

def Above (n : ℕ) (p : Site) :=
  (top n:ℤ)+1 < X p ∨ Z p = 2 ∨ (X p = top n ∧ Z p = 1)

def Bend (n : ℕ) (b : Bool) (p : Site) :=
  Upper n p ∧ (Above n p ↔ b = true)

theorem turn_mem (n : ℕ) (b : Bool) (m : 8 ≤ d) (h : d%2 = 0) (u : 0 < i) (v : i < d) :
    Bend n b (turn n b d i) := by
  cases b
  · change Bend _ false (ac _ _ _)
    unfold ac
    split_ifs <;> simp [Bend,Above,Upper,X,Y,Z] <;> omega
  change Bend _ true (bd _ _ _)
  unfold bd
  split_ifs <;> simp [Bend,Above,Upper,X,Y,Z] <;> omega

theorem turn_first (n : ℕ) (b : Bool) (d : ℕ) :
    turn n b d 0 = center n b (top n) := by
  cases b <;> simp [turn,bd,ac,center,exchange,flip,row,X,Y,Z]

theorem turn_last (b : Bool) (a : 2 ≤ n) (e : n%2 = 0) (m : 8 ≤ d) (h : d%2 = 0) :
    turn n b d d = center n b (top n+1) := by
  have r : n-1-(top n+1) = top n := by unfold top; omega
  cases b <;> simp [turn,bd,ac,center,exchange,flip,row,X,Y,Z,r] <;>
    split_ifs <;> first | omega | rfl

theorem center_first (n : ℕ) (b : Bool) :
    center n b 0 = (if b then 1 else 0,0,0) := by
  cases b <;> simp [center,exchange,flip,row,X,Y,Z]

theorem center_last (b : Bool) (a : 2 ≤ n) :
    center n b (n-1) = (if b then 0 else 1,0,1) := by
  have r : ¬ n-1 ≤ top n := by unfold top; omega
  cases b <;> simp [center,exchange,flip,row,X,Y,Z,r]

end CubicHP.Ratio.Weave
