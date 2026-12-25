module

public import SquareFold.Drawing

/-! Nonvacuity test. Use a thirty-letter linear word and a circle
origin at its last letter. Exercise both switches, a terminal,
a unit closing gap, and the outside marked pair. -/
@[expose] public section
namespace SquareFold.Drawing.Example
open SquareHP Rung
open Replay (translate)

def word : Word := .P :: List.replicate 29 .H

theorem letter (i : ℤ) (h : i=0 ∨ 2 ≤ i ∧ i < 30) : Present (hs word) 30 29 i := by
  have all : ∀ j : Idx word, 0 < j.val → j ∈ hs word := by decide +kernel
  rcases h with rfl|⟨l,u⟩
  · exact ⟨⟨29,by decide⟩,all _ (by decide),rfl⟩
  let j : Idx word := ⟨(i-1).toNat,by change _ < 30; omega⟩
  refine ⟨j,all _ (by dsimp [j]; omega),?_⟩
  simp only [j,tick]
  split <;> omega

def start := translate true 3 (.pair 1 1)
def back := translate true 0 (.back false false)
def again := translate true 2 (.pair 0 0)
def last := translate true 0 (.last 0 0)

theorem unit {M : ℤ → Prop} {n : ℤ} (l : 2 ≤ n) (a : M 0) (b : M n) : Chain [n] n M := by
  have h := Chain.step (n := n) (a := n) (xs := []) (d := 0) a (by omega)
    ⟨by omega,by omega,by omega⟩ (by intro; omega) (.nil (by rwa [add_zero]))
  rwa [add_zero] at h

def base : Base (hs word) start 21 2 (fun _ => True) where
  a := 5
  R := 25
  A := 2
  B := 2
  s := 29
  k := 1
  pos := by decide
  odd := rfl
  inward := rfl
  fits := by decide
  lo := by decide
  hi := by decide
  marks := ⟨letter 0 (by decide),letter 25 (by decide),
    Or.inr ⟨rfl,by decide,letter 26 (by decide),letter 29 (by decide)⟩⟩
  left := unit (n := 2) (by decide) (letter _ (by decide)) (letter _ (by decide))
  right := unit (M := fun i => Present (hs word) 30 29 (25-i)) (n := 2)
    (by decide) (letter _ (by decide)) (letter _ (by decide))
  rest := rfl
  room := by decide
  credit := by unfold Opening.loss; decide
  embed _ _ _ _ := letter _ (by omega)

theorem layout : Layout (hs word) 2 [last,again,back,start] 1 (fun _ => True) := by
  have a := begin_layout (m := true) base (by decide +kernel)
  have b := a.next (b := back) (d := 3) (e := 3)
    ⟨by decide,unit (n := 3) (by decide) trivial trivial,
      unit (n := 3) (by decide) trivial trivial,by decide⟩
  have c := b.next (b := again) (d := 3) (e := 3)
    ⟨by decide,unit (n := 3) (by decide) trivial trivial,
      unit (n := 3) (by decide) trivial trivial,by decide⟩
  exact c.next (b := last) (d := 4) (e := 4)
    ⟨by decide,unit (n := 4) (by decide) trivial trivial,
      unit (n := 4) (by decide) trivial trivial,by decide⟩

theorem schedule : Replay.Schedule true [.last 0 0,.pair 0 0,.back false false,.pair 1 1]
    [last,again,back,start] 4 15 := by
  have a := Replay.Schedule.step (marked := true) (e := .pair 1 1) .nil (by
    simp [Replay.admissible])
  have b := a.step (e := .back false false) (by exact ⟨by decide,trivial⟩)
  have c := b.step (e := .pair 0 0) (by exact ⟨by decide,trivial⟩)
  exact c.step (e := .last 0 0) ⟨by decide,rfl,by decide⟩

theorem test : ∃ f : Fold word, 7 ≤ paid f (hs word) := by
  obtain ⟨f,h⟩ := layout.bound schedule (by intro; omega)
  rw [show Opening.loss 1=2 from rfl] at h
  exact ⟨f,by omega⟩

end SquareFold.Drawing.Example
