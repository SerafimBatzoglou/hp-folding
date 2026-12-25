module

public import CubicHP.CutCanonical

/-! A local problem in diagonal coordinates. Width counts intervals,
not markers. The terminal ray can be used early only at a free end. -/
@[expose] public section
namespace CubicHP.Ratio.Slide
open Weave

structure Board where
  width : ℕ
  time : ℕ → ℕ
  H : ℕ → Prop
  due : ℕ → ℕ

namespace Board

def duration (s : Board) := s.time s.width
def charge (s : Board) := s.due s.width

structure OK (s : Board) : Prop where
  first : s.time 0 = 0
  empty : s.due 0 = 0
  strict : ∀ {i j}, i < j → j ≤ s.width → s.time i < s.time j
  even : ∀ i ≤ s.width, s.time i % 2 = 0
  mono : ∀ {i j}, i ≤ j → j ≤ s.width → s.due i ≤ s.due j

def diag (i : ℕ) : Site := (i,i,0)
def move (i : ℕ) (p : Site) : Site := (i + X p,i + Y p,Z p)

structure Slab (k : ℕ) (free : Bool) (p : Site) : Prop where
  side : X p ≤ Y p
  depth : Z p ≤ 0
  low : 0 ≤ X p + Y p
  high : X p + Y p < 2*(k:ℤ) ∨ free = true ∧ X p + Y p = 2*(k:ℤ)

structure Draw (s : Board) (free : Bool) (f : Line) : Prop where
  run : Weave.Run f s.duration
  zone : ∀ i < s.duration, Slab s.width free (f i)
  pins : ∀ i ≤ s.width, f (s.time i) = diag i
  score : Wins f s.duration s.H s.charge

def part (s : Board) (a b : ℕ) : Board :=
  ⟨b-a,fun i => s.time (a+i) - s.time a,fun i => s.H (s.time a+i),
    fun i => s.due (a+i) - s.due a⟩

def upto (s : Board) (b : ℕ) : Board := {s with width := b}

variable {s : Board} {a b i j k : ℕ} {f : Line} {p q : Site} {free : Bool}

theorem OK.le (h : s.OK) (l : i ≤ j) (u : j ≤ s.width) : s.time i ≤ s.time j := by
  rcases l.eq_or_lt with rfl|v
  · exact le_rfl
  exact (h.strict v u).le

theorem OK.upto (h : s.OK) (u : b ≤ s.width) : (s.upto b).OK :=
  ⟨h.first,h.empty,fun l q => h.strict l (Nat.le_trans q u),
    fun i q => h.even i (Nat.le_trans q u),fun l q => h.mono l (Nat.le_trans q u)⟩

theorem OK.part (h : s.OK) (l : a ≤ b) (u : b ≤ s.width) : (s.part a b).OK := by
  constructor
  · simp [Board.part]
  · simp [Board.part]
  · intro i j e m
    change j ≤ b-a at m
    have := h.strict (show a+i < a+j by omega) (by omega)
    have := h.le (show a ≤ a+i by omega) (by omega)
    simp only [Board.part]
    omega
  · intro i m
    change i ≤ b-a at m
    have := h.even (a+i) (by omega)
    have := h.even a (by omega)
    simp only [Board.part]
    omega
  intro i j e m
  change j ≤ b-a at m
  exact Nat.sub_le_sub_right (h.mono (Nat.add_le_add_left e a) (by omega)) _

theorem part_length (s : Board) (l : a ≤ b) :
    (s.part a b).duration = s.time b - s.time a := by
  simp [duration,part,Nat.add_sub_of_le l]

theorem part_charge (s : Board) (l : a ≤ b) :
    (s.part a b).charge = s.due b - s.due a := by
  simp [charge,part,Nat.add_sub_of_le l]

theorem move_zero (p : Site) : move 0 p = p := by simp [move,X,Y,Z]

theorem move_diag (i j : ℕ) : move i (diag j) = diag (i+j) := by
  simp [move,diag,X,Y,Z]

theorem move_inj (i : ℕ) : Function.Injective (move i) := by
  rintro ⟨x,y,z⟩ ⟨u,v,w⟩
  simp [move,X,Y,Z]

theorem move_adj (i : ℕ) (h : Adj p q) : Adj (move i p) (move i q) := by
  have e : move i q - move i p = q-p := by ext <;> simp [move,X,Y,Z]
  rwa [Adj,e]

theorem move_run (a : ℕ) (r : Weave.Run f k) : Weave.Run (fun i => move a (f i)) k :=
  ⟨fun i l j u e => r.simple i l j u (move_inj a e),fun i l => move_adj a (r.step i l)⟩

theorem move_wins {H : ℕ → Prop} (a : ℕ) (h : Wins f i H k) :
    Wins (fun x => move a (f x)) i H k := by
  obtain ⟨E,s,u⟩ := h
  refine ⟨E,s,fun x m => ?_⟩
  obtain ⟨l,v,r,t,e⟩ := u x m
  exact ⟨l,v,r,t,move_adj _ e⟩

theorem Slab.clear (z : Slab k free p) : Clear (k+1) p := by
  obtain ⟨u,v,a,b⟩ := z
  exact ⟨u,v,by omega,by omega⟩

theorem Draw.clear (h : s.Draw free f) (l : i ≤ s.duration) : Clear (s.width+1) (f i) := by
  rcases l.eq_or_lt with rfl|v
  · rw [duration,h.pins _ le_rfl]
    constructor <;> simp [diag,X,Y,Z]
    omega
  exact (h.zone i v).clear

theorem Draw.single (h : s.OK) (e : s.width = 0) (v : f 0 = diag 0) :
    s.Draw free f := by
  have z : s.duration = 0 := by rw [duration,e,h.first]
  constructor
  · rw [z]
    exact ⟨by intros; omega,by intros; omega⟩
  · intros; omega
  · intro i l
    rw [show i = 0 by omega,h.first,v]
  rw [charge,e,h.empty]
  exact Wins.zero _ _ _

end Board
end CubicHP.Ratio.Slide
