module

public import CubicHP.TrackCore

/-! Ordinary ladders reflected and read backwards extend the second
step of each gap. A short final gap leaves the closing ray clear. -/
@[expose] public section
namespace CubicHP.Ratio.Slide.Board
open Weave

def back (s : Board) : Board :=
  ⟨s.width,fun i => s.duration - s.time (s.width-i),fun j => s.H (s.duration-j),fun _ => 0⟩

def reversePlain (s : Board) := reflected (s.width+1) s.duration s.back.plain

def ResetEnd (s : Board) (free : Bool) :=
  free = true ∨ s.duration = s.time (s.width-1) + 2

variable {s : Board} {i j : ℕ} {free : Bool}

theorem OK.back (h : s.OK) : s.back.OK := by
  refine ⟨Nat.sub_self _,rfl,?_,?_,fun _ _ => le_refl _⟩
  · intro a b l r
    change b ≤ s.width at r
    have := h.strict (show s.width-b < s.width-a by omega) (Nat.sub_le _ _)
    have e : s.time (s.width-a) ≤ s.duration := h.le (Nat.sub_le _ _) le_rfl
    change s.duration - s.time (s.width-a) < s.duration - s.time (s.width-b)
    omega
  intro a _
  have v : s.duration % 2 = 0 := h.even _ le_rfl
  have := h.even (s.width-a) (Nat.sub_le _ _)
  change (s.duration - s.time (s.width-a)) % 2 = 0
  omega

theorem OK.back_length (h : s.OK) : s.back.duration = s.duration := by
  change s.duration - s.time (s.width-s.width) = _
  rw [Nat.sub_self,h.first,Nat.sub_zero]

theorem OK.plain_step (h : s.OK) (b : i < s.width)
    (l : s.time i < j) (r : j < s.time (i+1)) :
    s.plain j = move i (ladder (s.time (i+1)-s.time i) (j-s.time i)) := by
  have z : s.Block every i (i+1) := ⟨by omega,b,.inr (.inr rfl),.inr (.inr rfl),
    fun _ _ _ => by omega⟩
  rw [Board.plain,Board.plot,z.current h l.le r,ite_eq_right l.ne,z.next]
  rfl

theorem OK.plain_positive (h : s.OK) (b : 1 ≤ s.width) (u : s.time 1 = 2)
    (l : 0 < j) : 0 < X (s.plain j) + Y (s.plain j) := by
  by_cases k : j < s.time 1
  · rw [h.plain_step (i := 0) b (by rwa [h.first]) k,h.first,
        show j = 1 by omega,u,move_zero]
    decide
  have z := (h.latest every j).2.2.2 1 b (.inr (.inr rfl)) (by omega)
  rw [Board.plain,Board.plot]
  split
  · simp only [X,Y,diag]
    omega
  simp only [plainPlan,move,X,Y]
  unfold ladder
  split_ifs <;> simp only <;> omega

theorem OK.reverse_run (h : s.OK) : Weave.Run s.reversePlain s.duration := by
  have q := (h.back.plain rfl false).run
  rw [h.back_length] at q
  exact reflected_run _ q

theorem OK.reverse_pins (h : s.OK) (l : i ≤ s.width) :
    s.reversePlain (s.time i) = diag i := by
  have p := (h.back.plain rfl false).pins (s.width-i) (Nat.sub_le _ _)
  change s.back.plain (s.duration - s.time (s.width-(s.width-i))) = _ at p
  rw [Nat.sub_sub_self l] at p
  rw [reversePlain,reflected,p]
  simp [mirror,diag,X,Y,Z,Int.natCast_sub l]

theorem OK.reverse_slab (h : s.OK) (b : 1 ≤ s.width) (v : s.ResetEnd free)
    (l : j < s.duration) : Slab s.width free (s.reversePlain j) := by
  by_cases a : j = 0
  · have p := h.reverse_pins (Nat.zero_le _)
    rw [h.first] at p
    rw [a,p]
    constructor <;> simp [diag,X,Y,Z]
    omega
  have m : s.duration-j < s.back.duration := by rw [h.back_length]; omega
  let q := s.back.plain (s.duration-j)
  have y : Slab s.width false q := (h.back.plain rfl false).zone _ m
  have r : 0 < X q + Y q ∨ free = true := by
    rcases v with u|u
    · exact Or.inr u
    have e : s.back.time 1 = 2 := by
      change s.duration - s.time (s.width-1) = _
      omega
    exact Or.inl (h.back.plain_positive b e (by omega))
  have t := y.high.resolve_right (fun w => Bool.false_ne_true w.1)
  have v1 := y.side
  have v2 := y.depth
  have v3 := y.low
  change Slab s.width free (mirror (s.width+1) q)
  constructor <;> simp only [mirror,Nat.add_sub_cancel,X,Y,Z] at v1 v2 v3 r t ⊢ <;> try omega
  by_cases b : 0 < q.1 + q.2.1
  · exact Or.inl (by omega)
  exact Or.inr ⟨r.resolve_left b,by omega⟩

end CubicHP.Ratio.Slide.Board
