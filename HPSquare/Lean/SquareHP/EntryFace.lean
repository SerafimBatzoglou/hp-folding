module

public import SquareHP.ReadingArc
public import SquareHP.CornerPath

/-! Identify an actual face along a central attachment on the page
    of the corresponding activation. -/
@[expose] public section
namespace SquareHP
open Flux

def pageFace (c : Bool) (x y : Site) := if c then left x y else left y x

theorem pageFace_dist {o x y : Site} {d : ℤ} (a : Adj x y)
    (b : Box.dist o x ≤ d) (c : Bool) : supDist o (pageFace c x y) ≤ d+1 := by
  have := unit_cases a
  unfold Box.dist at b
  unfold supDist pageFace left
  cases c <;> simp only [west,south,↓reduceIte,Bool.false_eq_true] <;>
    split_ifs <;> omega

namespace Fold
variable {w : Word} (f : Fold w)
def sampleFace (c : Bool) (t : ℕ) := pageFace c (f.atTime t) (f.atTime (t+1))

theorem read_face {F : Site → ℤ} {c : Bool} {t : ℕ} :
    f.sample c F t ≠ 0 ↔ F (f.sampleFace c t) ≠ 0 := by
  cases c <;> simp [sampleFace,pageFace,sample,lhs,rhs]

end Fold

namespace Rails.Size.Program.Cell
variable {s : Size} {B : s.Program} {f : Fold B.schedule.tape.word} (C : B.Cell f)

theorem sample_exists (low : 672*(s.ceiling-f.score) < s.mobile)
    {r m : ℕ} (b : C.l ≤ r) (h : r < C.h) (u : r ≤ m) (v : m ≤ r+1) :
    ∃ t, t+1 < B.schedule.tape.word.length ∧
      betweenTimes (C.p m) (C.q m) t ∧ betweenTimes (C.p m) (C.q m) (t+1) ∧
      f.sampleFace (C.page r) t ∈ C.region := by
  have ne : (C.p m).val.val ≠ (C.q m).val.val := by
    intro eq
    have z : C.p m = C.q m := Subtype.ext (Fin.ext eq)
    exact (C.order m (by omega) (by omega)).ne (congrArg B.loc z)
  let t := min (C.p m).val.val (C.q m).val.val
  have len : t+1 < B.schedule.tape.word.length := by unfold t; omega
  have a : C.Hit t (C.page r) r m :=
    ⟨b,h,rfl,u,v,(probe_ne _ _ _).mpr ⟨le_rfl,by unfold t; omega⟩⟩
  exact ⟨t,len,by unfold betweenTimes t; omega,by unfold betweenTimes t; omega,
    f.read_face.mp (a.read_ne low len)⟩

end Rails.Size.Program.Cell
namespace Rails.Size.Program
variable {s : Size} (B : s.Program) (f : Fold B.schedule.tape.word)
  (low : 672*(s.ceiling-f.score) < s.mobile) {l : ℕ} (h : Block l)

theorem local_sample {i b r : ℕ} (ok : i+1 < (B.centers f l).card) (off : b ≤ 2)
    (u : l+b ≤ r) (v : r < l+b+2) (left : r ≤ l+2) (right : l+2 ≤ r+1) :
    let C := B.localCell f low h ok off
    ∃ t, t+1 < B.schedule.tape.word.length ∧
      betweenTimes (B.trackAt f low h i (l+2)) (B.trackAt f low h (i+1) (l+2)) t ∧
      betweenTimes (B.trackAt f low h i (l+2)) (B.trackAt f low h (i+1) (l+2)) (t+1) ∧
      f.sampleFace (C.page r) t ∈ C.region := by
  have e := (B.localCell f low h ok off).sample_exists low u v left right
  simp only [localCell,Aligned.cell,trackAt] at e ⊢
  exact e

end Rails.Size.Program
end SquareHP
