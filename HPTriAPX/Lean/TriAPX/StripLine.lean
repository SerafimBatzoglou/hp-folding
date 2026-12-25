module
public import TriAPX.PocketScale

/-! A list of horizontal strips and their polar spacings. Both rows
are first built left to right. Reversal can then be applied to either. -/
@[expose] public section
namespace TriAPX.Strip

structure Line where
  label : ℕ → ℕ
  gap : ℕ → ℤ
  positive : ∀ i, 0 < label i
  space : ∀ i, 0 < gap i

namespace Line
variable (A : Line) (b : Bool) (i : ℕ)

def height (b : Bool) : ℤ := if b then 1 else 0
def band (b : Bool) (y : ℤ) := if b then 1 ≤ y ∧ y ≤ 2 else -1 ≤ y ∧ y ≤ 0

def width (i : ℕ) : ℤ := 2*(A.label i : ℤ)+4
def x : ℕ → ℤ
  | 0 => 0
  | n+1 => x n + A.gap n + A.width n

def time : ℕ → ℤ
  | 0 => 0
  | n+1 => time n + A.gap n + steps (A.label n)

def socket := A.x i + A.gap i
def tick := A.time i + A.gap i
def shift := (A.socket i+1,(0 : ℤ))

theorem geometry : A.x (i+1) = A.socket i + A.width i ∧
    A.time (i+1) = A.tick i + steps (A.label i) ∧
    A.x i < A.socket i ∧ A.socket i < A.x (i+1) := by
  have := A.space i
  exact ⟨rfl,rfl,by unfold socket; omega,by rw [x]; unfold socket width; omega⟩

theorem nonneg : 0 ≤ A.x i ∧ 0 ≤ A.time i := by
  induction i with
  | zero => exact ⟨le_rfl,le_rfl⟩
  | succ i ih =>
    have := A.space i
    rw [x,time]
    unfold width steps
    omega

def link : Route where
  len := A.gap i
  atTime t := (A.x i+t,height b)
  nonneg := (A.space i).le
  step := by intros; simp [Adj,dirs]
  simple := by intro _ _ _ _ _ _ h; simp at h; exact h

def strip := (Exit.visit (A.label i) (by omega) b b).shift (A.shift i)

theorem link_sites {z : Site} (h : (A.link b i).visits z) :
    A.x i ≤ z.1 ∧ z.1 ≤ A.socket i ∧ z.2 = height b := by
  obtain ⟨t,l,r,rfl⟩ := h
  simp [link,socket] at *
  omega

theorem ends : (A.strip b i).start = (A.socket i,height b) ∧
    (A.strip b i).finish = (A.x (i+1),height b) := by
  obtain ⟨a,c⟩ := sockets (show 0 ≤ (A.label i : ℤ) by omega)
  rw [(A.geometry i).1]
  cases b <;> simp [strip,Exit.visit,Route.shift,Route.start,Route.finish,walk,clock,
    turn,a,c,height,shift,width] <;> omega

theorem bottom_edge {j t : ℤ} (u : t ≤ steps j)
    (e : (lower j t).1 = 2*j+3) : (lower j t).2 = 0 := by
  unfold steps at u
  unfold lower at e ⊢
  split_ifs at e ⊢ <;> simp only at * <;> omega

theorem strip_sites {z : Site} (h : (A.strip b i).visits z) :
    A.socket i ≤ z.1 ∧ z.1 ≤ A.x (i+1) ∧ band b z.2 ∧
      (b = false → z.1 = A.x (i+1) → z.2 = 0) := by
  obtain ⟨t,l,u,rfl⟩ := h
  change t ≤ steps (A.label i) at u
  obtain ⟨p,q⟩ := limits b l u
  have g := location (by omega) p q
  have e := bottom_edge q
  rw [(A.geometry i).1]
  cases b <;> simp [strip,Route.shift,Exit.visit,walk,turn,shift,band,width] <;> omega

end Line
end TriAPX.Strip
