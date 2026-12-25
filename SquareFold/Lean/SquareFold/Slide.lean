module

public import SquareFold.Layer

/-! Horizontal translations of one-row excursions. -/
@[expose] public section
namespace SquareFold.Rung
open SquareHP

variable {d e x : ℤ} {F I G J : Prop}

/-- Travel a units away from the old anchor, rise one, and travel
a+x units back. This includes the exact zero-length final segment. -/
def bend (a i : ℤ) : Site :=
  if i ≤ a then (-i,0) else (i-2*a-1,1)

def bent {a : ℤ} (out : 0 ≤ a) (back : 0 ≤ a+x)
    (len : d = 2*a+x+1) (need : 0 < a → F) (give : G → a+x = 0) :
    Lane d 1 x F G where
  path := bend a
  up := by decide
  span := by omega
  start := by simp [bend,out]
  finish := by
    rw [bend,ite_eq_right (by omega)]
    exact Prod.ext (by dsimp only; omega) rfl
  unique := by
    intro i j _ _ _ _ eq
    unfold bend at eq
    split_ifs at eq <;> simp only [Prod.mk.injEq] at eq <;> omega
  step := by
    intro i _ _
    unfold bend
    split_ifs <;> simp only [Fan.adj_iff] <;> omega
  band := by
    intro i _ _
    unfold bend
    split <;> dsimp only <;> omega
  bottom := by
    intro i l _ eq
    unfold bend at eq ⊢
    split_ifs at eq ⊢ <;> dsimp only at *
    · exact ⟨need (by omega),by omega⟩
    · omega
  top := by
    intro i _ u eq
    unfold bend at eq ⊢
    split_ifs at eq ⊢ <;> dsimp only at *
    · omega
    · exact ⟨fun g => by have := give g; omega,by omega⟩

def translate (a b : ℤ) (aa : 0 ≤ a) (ab : 0 ≤ a+x) (ba : 0 ≤ b) (bb : 0 ≤ b-x)
    (ld : d = 2*a+x+1) (le : e = 2*b-x+1)
    (fa : 0 < a → F) (fb : 0 < b → I) (ga : G → a+x = 0) (gb : J → b-x = 0) :
    Layer d e 1 x F I G J where
  left := bent aa ab ld fa ga
  right := bent ba (by omega) (by omega) fb (by intro g; have := gb g; omega)
  apart := by
    intro i j il ir jl jr eq
    change bend a i = reflect (bend b j) at eq
    unfold bend at eq
    split_ifs at eq <;> simp only [reflect,Prod.mk.injEq] at eq <;> omega

def slideRight (d e : ℤ) (hd : 2 ≤ d) (he : 2 ≤ e)
    (dEven : d%2 = 0) (eEven : e%2 = 0) :
    Layer d e 1 1 (2 < d) True False (e=2) :=
  translate (d/2-1) (e/2) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by intros; omega) (fun _ => trivial)
    (by intro h; contradiction) (by intros; omega)

def slideLeft (d e : ℤ) (hd : 2 ≤ d) (he : 2 ≤ e)
    (dEven : d%2 = 0) (eEven : e%2 = 0) :
    Layer d e 1 (-1) True (2 < e) (d=2) False :=
  translate (d/2) (e/2-1) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (fun _ => trivial) (by intros; omega)
    (by intros; omega) (by intro h; contradiction)

theorem bonus_right (r : Layer d e 1 1 F I G J) :
    Adj (r.left.path d) (r.rightPath 0) := by
  rw [r.left.finish,r.right_start]
  decide

theorem bonus_left (r : Layer d e 1 (-1) F I G J) :
    Adj (r.left.path 0) (r.rightPath e) := by
  rw [r.left.start,r.right_finish]
  decide

theorem bonus_switch (r : Layer d e 1 0 F I G J) :
    Adj (r.left.path 0) (r.left.path d) ∧ Adj (r.rightPath 0) (r.rightPath e) := by
  rw [r.left.start,r.left.finish,r.right_start,r.right_finish]
  decide

end SquareFold.Rung
