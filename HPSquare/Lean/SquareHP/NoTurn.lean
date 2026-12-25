module

public import SquareHP.CornerCount

/-! Consecutive internal steps of a retained mobile piece have the
    very same signed axis in every low-loss fold of the generated word. -/
@[expose] public section
namespace SquareHP.Rails.Size.Plan
open Quadrant

private theorem page_inj {c i j : Bool} {n : ℤ}
    (eq : (if (if i then !c else c) then n else n-1) =
      (if (if j then !c else c) then n else n-1)) : i = j := by
  cases i <;> cases j <;> cases c <;> simp at eq ⊢ <;> omega

variable {P : Plan} {f : Fold P.word} {low : 672*(P.size.ceiling-f.score) < P.size.mobile}
  {h : Program.Block 10} {j a b : ℕ} {v w : Site}

namespace SectionArc
variable (A : P.SectionArc f j v w a b) (S : P.Scaled) (C : P.Cluster f low h j)
include A

theorem local_field :
    f.Crossing (P.origin f 10 j) (P.reading j) a b
      (f.localField (P.origin f 10 j) (P.reading j) a b) :=
  f.crossing (A.start.trans A.stop) A.valid A.enter.1 A.leave.1 A.inner

include S C

theorem balanced {F : Site → ℤ} (X : f.Crossing (P.origin f 10 j) (P.reading j) a b F) :
    Balanced (fun s => F (cornerFace (P.origin f 10 j) (P.reading j) s)) := by
  obtain ⟨D,e,U⟩ := C.placement S
  obtain ⟨c,pages⟩ := C.pages
  have value (s : Signs) :
      F (cornerFace (P.origin f 10 j) (P.reading j) (e s)) =
        if (if s.2 then !c else c) then f.lhs F a else f.lhs F a - 1 := by
    obtain ⟨t,l,u,path⟩ := U.corner_test A.toReadingArc S s
    have q := (X.path (A.avoids C s) path).symm.trans
      (X.value l (lt_trans (Nat.lt_succ_self t) u) (C.entryPage s))
    rw [pages] at q
    exact q
  apply balanced_of_pairing e
  intro i k eq
  exact page_inj ((value i).symm.trans (eq.trans (value k)))

theorem same (u : v ∈ dirs) (t : w ∈ dirs) : v = w := by
  have z := (S.reading_bounds C.valid).1
  exact A.local_field.straight (P.drift_limit.1.trans_lt z) u t A.enter.2 A.leave.2
    (A.balanced S C A.local_field)

end SectionArc

theorem Leg.no_turn (L : P.Leg f low h j) (R : P.Leg f low h (j+1)) (S : P.Scaled)
    (u : Bearing (P.origin f 10 j) (P.origin f 10 (j+1)) v (P.flight 10 j) P.drift)
    (z : Bearing (P.origin f 10 (j+1)) (P.origin f 10 (j+1+1)) w (P.flight 10 (j+1)) P.drift) :
    v = w := by
  obtain ⟨x,y,A⟩ := L.section_arc R S u z
  exact A.same S L.last u.unit z.unit

end SquareHP.Rails.Size.Plan
