module

public import SquareFold.LaneCircle

/-! Recover a geometric move from a legal active transition. If both
advances are unit, an odd switch preserves both free rays. -/
@[expose] public section
namespace SquareFold.Lane.Single
open Circle Circle.Partial

def mode (odd use both : Bool) : Mode :=
  if odd then (if use || both then .swap else .low)
  else if use then .slide else .link

def permits (odd clear both left right : Bool) : Mode → Bool
  | .link => !odd
  | .low => odd && left && right
  | .swap => odd && (clear || both)
  | .slide => !odd && clear

def nextFree (clear both : Bool) : Mode → Bool
  | .link => clear
  | .low => true
  | .swap => both
  | .slide => false

def amount (left right : Bool) : Mode → ℕ
  | .swap => left.toNat+right.toNat
  | .slide => 1
  | _ => 0

theorem truth : ∀ o u f b l r : Bool, allows o u f b l r = true →
    permits o f b l r (mode o u b) = true ∧
    nextFree f b (mode o u b) = free o u f b ∧
    bonus o u l r ≤ amount l r (mode o u b) := by decide +kernel

variable {n c s l : ℕ} {a i j x y : Fin n} {col : Fin n → Bool} {p : Info n}

theorem xor_ne {a b : Bool} (e : (a ^^ b) = true) : a ≠ b := by
  cases a <;> cases b <;> simp_all

theorem as_move (p : Info n) (col : Fin n → Bool) (m : Mode) (f : Bool)
    (h : turn a i < turn a x) (u : turn a x < turn a y) (b : turn a y < turn a j)
    (o : col i ≠ col j) (e : col x ≠ col y)
    (ok : permits (col i ^^ col x) f (p.near i x && p.near y j) (p.far i x) (p.far y j) m = true) :
    passes p col a i j f ⟨m,x,y⟩ = true ∧
    exits p i j f ⟨m,x,y⟩ = nextFree f (p.near i x && p.near y j) m ∧
    extra p i j ⟨m,x,y⟩ = amount (p.far i x) (p.far y j) m := by
  have z : (col i ^^ col x) = (col i != col x) := by cases col i <;> cases col x <;> rfl
  have t (i j : Fin n) : p.credit i j = (p.far i j).toNat := by
    unfold Info.credit
    cases p.far i j <;> rfl
  rw [z] at ok
  cases m <;> simp only [passes,Bool.and_eq_true,decide_eq_true_eq,h,u,b,permits,
    exits,nextFree,extra,amount,t] at ok ⊢ <;> simp_all

theorem step_of_masks (m : Masks col p c s l) (f use : Bool) (old : col i ≠ col j)
    (left : turn a i < turn a x) (inner : turn a x < turn a y) (right : turn a y < turn a j)
    (ok : (step c s l (code a i) (code a j) (code a x) (code a y) f use).ok = true) :
    col x ≠ col y ∧
    ∃ r : Mode, passes p col a i j f ⟨r,x,y⟩ = true ∧
      exits p i j f ⟨r,x,y⟩ =
        (step c s l (code a i) (code a j) (code a x) (code a y) f use).fresh ∧
      (step c s l (code a i) (code a j) (code a x) (code a y) f use).gain ≤
        extra p i j ⟨r,x,y⟩ + p.credit x y := by
  have nz : code a x ≠ 0 := (Nat.two_pow_pos _).ne'
  simp only [step,nz,ne_eq,not_false_eq_true,decide_true,Bool.and_true,Bool.not_true,
    Bool.false_or,Bool.true_and,Bool.and_eq_true,m.label,m.near_code left,m.near_code right,
    m.far_code left,m.far_code right,m.far_code inner] at ok ⊢
  have opp := xor_ne ok.1.2
  obtain ⟨allowed,ff,g⟩ := truth _ _ _ _ _ _ ok.2
  obtain ⟨a1,a2,a3⟩ := as_move p col _ f left inner right old opp allowed
  refine ⟨opp,_,a1,a2.trans ff,?_⟩
  rw [a3]
  have e : p.credit x y = (p.far x y).toNat := by
    unfold Info.credit; cases p.far x y <;> rfl
  rw [e,Nat.add_comm]
  exact Nat.add_le_add_right g _

end SquareFold.Lane.Single
