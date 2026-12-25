module

public import SquareHP.Run

/-! Traverse pairs of rows or pairs of columns. Width and height
    count lattice sites. One-site-wide strips are allowed. -/
@[expose] public section
namespace SquareHP.Draw

def rect (x y : ℤ) (w h : ℕ) (p : Site) :=
  x ≤ p.1 ∧ p.1 < x+w ∧ y ≤ p.2 ∧ p.2 < y+h

theorem neighbor {p q : Site} (h :
    (q.1 = p.1 + 1 ∧ q.2 = p.2) ∨ (q.1 = p.1 - 1 ∧ q.2 = p.2) ∨
    (q.1 = p.1 ∧ q.2 = p.2 + 1) ∨ (q.1 = p.1 ∧ q.2 = p.2 - 1)) : Adj p q := by
  simp only [Adj,dirs,Finset.mem_insert,Finset.mem_singleton,Prod.ext_iff,
    Prod.fst_sub,Prod.snd_sub]
  omega

namespace Run
variable {a b : Site} {n w h : ℕ} {x y : ℤ}

theorem flip (r : Run a b n (rect x y w h)) :
    Run a.swap b.swap n (rect y x h w) := by
  apply r.transform Prod.swap (fun _ _ eq => by simpa using congrArg Prod.swap eq)
  · intro p q e
    apply neighbor
    have := unit_cases e
    dsimp
    omega
  intro p u
  exact ⟨u.2.2.1,u.2.2.2,u.1,u.2.1⟩

theorem row (x y : ℤ) (hw : 0 < w) :
    Run (x,y) (x+w-1,y) w (rect x y w 1) := by
  refine ⟨hw,fun i => (x+i,y),by simp,?_,?_,?_,?_⟩
  · exact Prod.ext (by dsimp; omega) rfl
  · intro i _
    apply neighbor
    dsimp
    omega
  · intro i j a _ eq
    have := congrArg Prod.fst eq
    dsimp at this
    omega
  intro i hi
  unfold rect
  dsimp
  omega

theorem column (x y : ℤ) (hh : 0 < h) :
    Run (x,y) (x,y+h-1) h (rect x y 1 h) := (row y x hh).flip

theorem two_rows (x y : ℤ) (hw : 0 < w) :
    Run (x,y) (x,y+1) (w+w) (rect x y w 2) := by
  apply (row x y hw).splice (row x (y+1) hw).reverse
  · apply neighbor; dsimp; omega
  all_goals unfold rect; intros; omega

theorem rows {h : ℕ} (x y : ℤ) (hw : 0 < w) (hh : 0 < h) (even : h%2 = 0) :
    Run (x,y) (x,y+h-1) (w*h) (rect x y w h) := by
  by_cases b : h = 2
  · subst h
    rw [mul_two,show y+↑(2:ℕ)-1 = y+1 by omega]
    exact two_rows x y hw
  have k := rows x (y+2) hw (show 0 < h-2 by omega) (by omega)
  rw [show y+2+↑(h-2:ℕ)-1 = y+h-1 by omega] at k
  rw [show w*h = w+w+w*(h-2) by
    conv => lhs; rw [show h = 2+(h-2) by omega, Nat.mul_add,mul_two]]
  apply (two_rows x y hw).splice k
  · apply neighbor; dsimp; omega
  all_goals unfold rect; intros; omega
termination_by h
decreasing_by omega

theorem columns (x y : ℤ) (hw : 0 < w) (hh : 0 < h) (even : w%2 = 0) :
    Run (x,y) (x+w-1,y) (w*h) (rect x y w h) := by
  rw [Nat.mul_comm]
  exact (rows y x hh hw even).flip

end Run
end SquareHP.Draw
