module

public import CubicHP.TrackUnderParts

/-! Join all three portions without overlap. Both odd offsets
around the paid H may be arbitrarily large. -/
@[expose] public section
namespace CubicHP.Ratio.Slide.Board
open Weave

def under (h t d i : ℕ) : Site :=
  if i < h then descent h i else
    if i ≤ t then ground (t-h) (t-i) else ascent t d i

structure Under (h t d : ℕ) : Prop where
  first : 4 ≤ h
  enter : h+3 ≤ t
  exit : t+3 ≤ d
  even : h%2 = 0
  leftOdd : (t-h)%2 = 1
  rightOdd : (d-t)%2 = 1

variable {h t d i j : ℕ}

theorem under_simple (p : 4 ≤ h) (e : h%2 = 0)
    (l : i ≤ d) (r : j ≤ d) (x : under h t d i = under h t d j) : i = j := by
  have dg (i j : ℕ) (a : i < h) (b : h ≤ j) : descent h i ≠ ground (t-h) (t-j) := by
    intro u
    have y := (descent_space a).2
    have z := (ground_space (show t-j ≤ t-h by omega)).2
    rw [u] at y
    omega
  have da (i j : ℕ) (a : i < h) (b : t < j) (c : j ≤ d) :
      descent h i ≠ ascent t d j := by
    intro u
    have y := (descent_space a).2
    have z := (ascent_space b c).2
    rw [u] at y
    omega
  have ga (i j : ℕ) (a : h ≤ i) (b : t < j) (c : j ≤ d) :
      ground (t-h) (t-i) ≠ ascent t d j := by
    intro u
    have y := (ground_space (show t-i ≤ t-h by omega)).2
    have z := (ascent_space b c).2
    rw [u] at y
    omega
  unfold under at x
  split_ifs at x
  · exact (descent_run p e).simple _ (by omega) _ (by omega) x
  · exact False.elim (dg i j (by omega) (by omega) x)
  · exact False.elim (da i j (by omega) (by omega) r x)
  · exact False.elim (dg j i (by omega) (by omega) x.symm)
  · have := ground_simple (by omega : t-i ≤ t-h) (by omega : t-j ≤ t-h) x
    omega
  · exact False.elim (ga i j (by omega) (by omega) r x)
  · exact False.elim (da j i (by omega) (by omega) l x.symm)
  · exact False.elim (ga j i (by omega) (by omega) l x.symm)
  exact ascent_simple x

namespace Under
variable (u : Under h t d)
include u

theorem run : Weave.Run (under h t d) d := by
  refine ⟨fun _ l _ r => under_simple u.first u.even l r,?_⟩
  intro i _
  have a := u.first
  have b := u.enter
  have c := u.exit
  unfold under
  split_ifs <;> try omega
  · exact (descent_run a u.even).step i (by omega)
  · rw [show i+1=h by omega,ground_start u.leftOdd,
        descent,ite_eq_right (by omega),ite_eq_right (by omega)]
    decide
  · rw [show t-i=t-(i+1)+1 by omega]
    exact ground_adj (by omega)
  · rw [show i=t by omega,Nat.sub_self,ground_corner,ascent,ite_eq_left (by omega)]
    simp [Adj,dirs,Prod.mk_sub_mk]
  exact ascent_adj c u.rightOdd

omit u in
theorem slab (l : i < d) : Slab 2 true (under h t d i) := by
  unfold under
  split_ifs
  · exact (descent_space (by assumption)).1
  · exact (ground_space (by omega : t-i ≤ t-h)).1
  exact (ascent_space (by omega : t < i) l.le).1

theorem origin : under h t d 0 = diag 0 := by
  have := u.first
  rw [under,ite_eq_left (by omega),descent,ite_eq_left (by omega)]
  rfl

theorem middle : under h t d h = diag 1 := by
  have := u.enter
  rw [under,ite_eq_right (by omega),ite_eq_left (by omega),ground_start u.leftOdd]

theorem corner : under h t d t = (1,2,0) := by
  have := u.enter
  rw [under,ite_eq_right (by omega),ite_eq_left le_rfl,Nat.sub_self,ground_corner]

theorem last : under h t d d = diag 2 := by
  have := u.enter
  have := u.exit
  rw [under,ite_eq_right (by omega),ite_eq_right (by omega),ascent,ite_eq_right (by omega)]
  simp [diag]

theorem wins {H : ℕ → Prop} {k : ℕ} (l : H h) (p : H t) (r : H d) (v : k ≤ 2) :
    Wins (under h t d) d H k := by
  have a := u.enter
  have b := u.exit
  refine ⟨{(h,t),(t,d)},?_,?_⟩
  · have e : ((h,t) : Weave.Edge) ≠ (t,d) := by simp; omega
    rwa [Finset.card_insert_of_notMem (by simpa using e),Finset.card_singleton]
  intro x hx
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl|rfl
  · refine ⟨show t ≤ d by omega,show h+1 < t by omega,l,p,?_⟩
    change Adj (under h t d h) (under h t d t)
    rw [u.middle,u.corner]
    decide
  refine ⟨le_rfl,show t+1 < d by omega,p,r,?_⟩
  change Adj (under h t d t) (under h t d d)
  rw [u.corner,u.last]
  decide

end Under
end CubicHP.Ratio.Slide.Board
