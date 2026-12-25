module

public import CubicHP.TrackBox

/-! The six edges stay distinct for every entrance length. -/
@[expose] public section
namespace CubicHP.Ratio.Slide.Board
open Weave

theorem box_wins {u k : ℕ} {H : ℕ → Prop} (p : 2 ≤ u) (a : H 0)
    (b : ∀ i ≤ 7, H (u+i)) (v : k ≤ 6) : Wins (boxPath u) (u+8) H k := by
  have o : boxPath u 0 = (0,0,0) := by rw [box_left p (Nat.zero_le _),ramp,ite_eq_left (by omega)]; rfl
  have e : boxPath u u = boxEnd 0 := box_point u 0
  refine ⟨{(0,u+1),(u,u+3),(u,u+5),(u+1,u+6),(u+2,u+7),(u+4,u+7)},?_,?_⟩
  · repeat rw [Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]; omega)]
    rw [Finset.card_singleton]
    exact v
  intro x m
  simp only [Finset.mem_insert,Finset.mem_singleton] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨show u+1 ≤ u+8 by omega,show 0+1 < u+1 by omega,a,b 1 (by decide),?_⟩
    change Adj (boxPath u 0) (boxPath u (u+1))
    rw [o,box_point]; decide
  · refine ⟨show u+3 ≤ u+8 by omega,show u+1 < u+3 by omega,b 0 (by decide),b 3 (by decide),?_⟩
    change Adj (boxPath u u) (boxPath u (u+3))
    rw [e,box_point]; decide
  · refine ⟨show u+5 ≤ u+8 by omega,show u+1 < u+5 by omega,b 0 (by decide),b 5 (by decide),?_⟩
    change Adj (boxPath u u) (boxPath u (u+5))
    rw [e,box_point]; decide
  · refine ⟨show u+6 ≤ u+8 by omega,show u+1+1 < u+6 by omega,b 1 (by decide),b 6 (by decide),?_⟩
    change Adj (boxPath u (u+1)) (boxPath u (u+6))
    rw [box_point,box_point]; decide
  · refine ⟨show u+7 ≤ u+8 by omega,show u+2+1 < u+7 by omega,b 2 (by decide),b 7 le_rfl,?_⟩
    change Adj (boxPath u (u+2)) (boxPath u (u+7))
    rw [box_point,box_point]; decide
  refine ⟨show u+7 ≤ u+8 by omega,show u+4+1 < u+7 by omega,b 4 (by decide),b 7 le_rfl,?_⟩
  change Adj (boxPath u (u+4)) (boxPath u (u+7))
  rw [box_point,box_point]; decide

theorem box_draw {s : Board} {u : ℕ} (free : Bool) (h : s.OK) (p : 2 ≤ u) (e : u%2 = 0)
    (w : s.width = 2) (m : s.time 1 = u+6) (r : s.duration = u+8)
    (a : s.H 0) (b : ∀ i ≤ 7, s.H (u+i)) (v : s.charge ≤ 6) : s.Draw free (boxPath u) := by
  constructor
  · rw [r]; exact box_run p e
  · rw [w,r]; exact fun _ => box_zone free
  · intro i l
    rcases (show i = 0 ∨ i = 1 ∨ i = s.width by omega) with rfl|rfl|rfl
    · rw [h.first,box_left p (Nat.zero_le _),ramp,ite_eq_left (by omega)]
      rfl
    · rw [m,box_point]; rfl
    change boxPath u s.duration = _
    rw [r,w,box_point]; rfl
  rw [r]
  exact box_wins p a b v

end CubicHP.Ratio.Slide.Board
