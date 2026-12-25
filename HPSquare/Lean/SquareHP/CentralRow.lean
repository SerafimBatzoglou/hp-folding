module

public import SquareHP.CornerTest

/-! The entire section cut out by two first hits stays on row 12
    in the word. This statement concerns labels, not physical height. -/
@[expose] public section
namespace SquareHP.Rails.Size

namespace Program
variable {s : Size} (B : s.Program) {f : Fold B.schedule.tape.word}

def OnRow (m t : ℕ) := ∃ x y, B.lineNo x = m ∧ B.lineNo y = m ∧ betweenTimes x y t

theorem Cell.row_of_read {B : s.Program} {f : Fold B.schedule.tape.word}
    (C : B.Cell f) {t m : ℕ} {c : Bool} (u : B.OnRow m t)
    (len : t+1 < B.schedule.tape.word.length) (mem : f.sampleFace c t ∈ C.region) :
    ∃ r, C.l ≤ r ∧ r < C.h ∧ r ≤ m ∧ m ≤ r+1 ∧ C.page r = c := by
  obtain ⟨x,y,a,b,z⟩ := u
  obtain ⟨r,k,U⟩ := C.hit len (f.read_face.mpr mem)
  have p := U.bot.trans U.lower
  have q := U.upper.trans U.top
  obtain ⟨g,h⟩ := (probe_ne _ _ _).mp U.step
  have e : m = k := a.symm.trans
    ((B.common_row (a.trans b.symm) (C.rows k p q) z ⟨g,h.le⟩).trans (C.rowP _ p q))
  subst k
  exact ⟨r,U.bot,U.top,U.lower,U.upper,U.side⟩

end Program

namespace Plan
variable (P : Plan)

theorem central_index {j : ℕ} (hj : j < P.size.groups) :
    ∃ x : HPos P.word, P.program.lineNo x = 12 ∧ x.val.val = P.originTime 10 j := by
  have h : Program.Block 10 := .inr (.inl rfl)
  have z := P.limits h (j := j) hj
  have n : P.startRank 10 j < P.size.width (row 6) := by
    change P.startRank 10 j < P.size.width 12
    rw [h.width P.size 12 (by decide) (by decide)]
    omega
  let p : Mark P.size := ⟨⟨6,by decide⟩,⟨P.startRank 10 j,n⟩⟩
  refine ⟨p.site P.program.schedule.tape,?_,P.program.schedule.read_time p⟩
  rw [Program.lineNo,Program.arm,P.program.arm_site]
  rfl

theorem between_origins {j k t : ℕ} (a : j < P.size.groups) (b : k < P.size.groups)
    (u : P.originTime 10 j ≤ t) (v : t ≤ P.originTime 10 k) : P.program.OnRow 12 t := by
  obtain ⟨x,l,e⟩ := P.central_index a
  obtain ⟨y,r,g⟩ := P.central_index b
  exact ⟨x,y,l,r,by unfold betweenTimes; rw [e,g]; omega⟩

end Plan
end SquareHP.Rails.Size
