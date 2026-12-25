module

public import SquareFold.Moves

/-! End-to-end regression on an ordinary 12-letter word. The four
claims are three rungs and one bonus across the final slide. -/
@[expose] public section
namespace SquareFold.Demo
open SquareHP SquareHP.Letter Rung

def word : Word := [H,P,H,P,H,P,P,H,P,H,P,H]
def labels := Present (hs word) 14 0

theorem at₀ : labels 0 := ⟨⟨0,by decide⟩,by decide,by decide⟩
theorem at₂ : labels 2 := ⟨⟨2,by decide⟩,by decide,by decide⟩
theorem at₄ : labels 4 := ⟨⟨4,by decide⟩,by decide,by decide⟩
theorem at₇ : labels 7 := ⟨⟨7,by decide⟩,by decide,by decide⟩
theorem at₉ : labels 9 := ⟨⟨9,by decide⟩,by decide,by decide⟩
theorem at₁₁ : labels 11 := ⟨⟨11,by decide⟩,by decide,by decide⟩

def riseStep : Segment 14 11 labels clear 1 := by
  letI : Decidable clear.left := isTrue trivial
  letI : Decidable clear.right := isTrue trivial
  exact Segment.evenLink (d := 2) (e := 2) (R := 11) (n := 14) (M := labels)
    clear (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) at₂ at₉

def slideStep : Segment 14 riseStep.inner riseStep.remap riseStep.output 2 :=
  Segment.rightward (d := 2) (e := 2) (R := 7) (n := 14) (M := riseStep.remap)
    riseStep.output (by decide) (by decide) (by decide) (by decide)
    (fun _ => Or.inl trivial) (Or.inl trivial) (by decide) (by decide) at₉ at₄ at₇

def schedule : Schedule 14 11 labels clear 3 :=
  .more riseStep (.last slideStep)

def drawing : Fold word :=
  schedule.compile.result word 0 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

theorem certified : 4 ≤ drawing.score :=
  schedule.realizes (hs word) (by exact fun _ h => h) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) at₀ at₁₁

def expected : List (ℤ × ℤ) :=
  [(0,0),(0,1),(0,2),(0,3),(1,3),(1,4),(2,4),(2,3),(2,2),(1,2),(1,1),(1,0)]

theorem coordinates : List.ofFn drawing.pos = expected := by decide +kernel

/-- Recount all eligible pairs in index order without using the score,
the step relation or the rung credits. -/
def direct (v : List (ℤ × ℤ)) : List (ℕ × ℕ) :=
  (List.range word.length).flatMap fun i =>
    ((List.range word.length).filter fun j =>
      let p := v.getD i (0,0)
      let q := v.getD j (0,0)
      decide (i+1 < j ∧ word[i]? = some H ∧ word[j]? = some H ∧
        (p.1-q.1).natAbs + (p.2-q.2).natAbs = 1)).map fun j => (i,j)

theorem actual : direct (List.ofFn drawing.pos) = [(0,11),(2,9),(4,7),(4,9)] := by
  rw [coordinates]
  decide +kernel

end SquareFold.Demo
