module

public import SquareHP.EntryFace

/-! For each of the four labels, start on a face incident with a
    strict interior step of the reading arc, on the prescribed page.
    Both slots of a half have the same page. The halves have opposite pages. -/
@[expose] public section
namespace SquareHP.Rails.Size.Plan
open Quadrant

def entryBand (s : Signs) : ℕ := if s.2 then 12 else 11

namespace Cluster
variable {P : Plan} {f : Fold P.word} {low : 672*(P.size.ceiling-f.score) < P.size.mobile}
  {h : Program.Block 10} {j : ℕ} (C : P.Cluster f low h j)

noncomputable def entryPage (s : Signs) := (C.cell s).page (entryBand s)

theorem entry_bounds (s : Signs) :
    (C.cell s).l ≤ entryBand s ∧ entryBand s < (C.cell s).h ∧
    entryBand s ≤ 12 ∧ 12 ≤ entryBand s + 1 := by
  change 10+activeBase s ≤ _ ∧ entryBand s < 10+activeBase s+2 ∧ _
  unfold activeBase entryBand
  split <;> decide

theorem pages : ∃ c : Bool, ∀ s : Signs, C.entryPage s = if s.2 then !c else c := by
  let a : Signs := (false,false)
  obtain ⟨u,v,_⟩ := C.entry_bounds a
  refine ⟨C.entryPage a,fun s => ?_⟩
  obtain ⟨m,n,_⟩ := C.entry_bounds s
  unfold entryPage
  change (C.cell a).l ≤ 11 at u
  change 11 < (C.cell a).h at v
  unfold entryBand at m n ⊢
  simp only [a,Bool.false_eq_true,↓reduceIte]
  split
  next eq =>
    rw [ite_eq_left eq] at m n
    have e := (C.cell a).opposite (C.cell s) low u v m n
    exact (show ∀ b c : Bool, b ≠ c → c = !b by decide) _ _ e
  next eq =>
    rw [ite_eq_right eq] at m n
    exact (C.cell s).common_page (C.cell a) m n u v

theorem sample_at (s : Signs) :
    let x := P.program.trackAt f low h (P.ordinal f low h j s) (10+2)
    let y := P.program.trackAt f low h (P.ordinal f low h j s+1) (10+2)
    ∃ t, t+1 < P.word.length ∧ betweenTimes x y t ∧ betweenTimes x y (t+1) ∧
      f.sampleFace (C.entryPage s) t ∈ (C.cell s).region := by
  obtain ⟨i,k,u,z⟩ := C.entry_bounds s
  exact P.program.local_sample f low h (C.trigger s).held.1 (activeOff s)
    (r := entryBand s) i k u z

variable {C} {D : Signs → Box} {e : Signs ≃ Signs} (U : C.Placement D e)
  {v w : Site} {a b : ℕ} (A : P.ReadingArc f j v w a b)
include A

theorem entry (S : P.Scaled) (C : P.Cluster f low h j) (s : Signs) :
    ∃ t, a < t ∧ t+1 < b ∧ f.sampleFace (C.entryPage s) t ∈ (C.cell s).region ∧
      supDist (P.origin f 10 j) (f.sampleFace (C.entryPage s) t) ≤ P.cut 10 j := by
  obtain ⟨t,len,m,n,mem⟩ := C.sample_at s
  have left := (A.attachment S C s m).1
  have right := (A.attachment S C s n).2.1
  have d := ((C.trigger s).attachment m).2.2
  have x := pageFace_dist (f.step_time len) d (C.entryPage s)
  have := S.active_bounds h C.valid
  exact ⟨t,left,right,mem,x.trans (by omega)⟩

include U in
theorem Placement.corner_test (S : P.Scaled) (s : Signs) :
    ∃ t, a < t ∧ t+1 < b ∧
    Reach (fun y => y ∈ (C.cell s).region ∧ FaceArea (P.origin f 10 j) (P.reading j) y)
      (f.sampleFace (C.entryPage s) t) (cornerFace (P.origin f 10 j) (P.reading j) (e s)) := by
  obtain ⟨t,i,k,m,n⟩ := entry A S C s
  exact ⟨t,i,k,U.to_corner S s m n⟩

end Cluster
end SquareHP.Rails.Size.Plan
