module
public import TriAPX.OrdinaryDisk

/-! Combine the two ordinary frames with the third frame and the
P-star patch. The long lead after the patch never enters the cost. -/
@[expose] public section
namespace TriAPX.Slots.GuardScale
variable {k : ℕ} {α : Type} [Fintype α] {S : GuardScale k} {B : Triples α}

structure LeadPair (S : GuardScale k) (B : Triples α) (D E : Triples (PairId k)) where
  one : Located D B false
  two : Located E B true
  origin : Idx B.word
  start : origin.val ≤ one.I.lo.val
  lead : (one.I.lo.val : ℤ) - origin.val ≤ S.K
  ordered : one.I.hi.val < two.I.lo.val
  bridge : (two.I.lo.val : ℤ) - one.I.hi.val ≤ 2*S.K

abbrev Front (S : GuardScale k) (B : Triples α) :=
  LeadPair S B (S.unit false).frameText (S.unit true).frameText

namespace Front
variable (F : Front S B)

abbrev first : S.Occurrence B false := F.one
abbrev second : S.Occurrence B true := F.two

structure Last (F : Front S B) where
  frame : Frame B.word k
  patch : GuardPair B.word k
  approach : F.second.I.hi.val < patch.front.lo
  lead : patch.front.hi < frame.start
  left : frame.A.rear.hi < patch.rear.lo
  right : patch.rear.hi < frame.B.rear.lo

variable (C : F.Last)

theorem sequence : F.first.frame.finish < F.second.frame.start ∧
    F.second.frame.finish < C.patch.front.lo ∧ F.second.frame.finish < C.frame.start := by
  have g := F.second.extent.2.2.trans_lt C.approach
  have a := F.first.extent.2.2.trans_lt (F.ordered.trans_le F.second.extent.1)
  have u : C.patch.front.lo ≤ C.patch.front.hi := by
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (S.live.trans_le C.patch.count)
    have h := C.patch.bank.marked hi
    obtain ⟨j,hj⟩ := Finset.card_pos.mp (Nat.zero_lt_one.trans (Finset.mem_filter.mp h).2)
    have r := C.patch.initial i hi j hj
    exact r.1.trans r.2
  exact ⟨a,g,g.trans_le (u.trans C.lead.le)⟩

def roof : Roof B.word k where
  unit := ![F.first.frame,F.second.frame,C.frame]
  patch := C.patch
  origin := F.origin
  start := F.start.trans F.first.extent.1
  ordered := by
    obtain ⟨a,_,b⟩ := F.sequence C
    have c := a.trans_le (F.second.extent.2.1.trans b.le)
    intro i j h
    fin_cases i <;> fin_cases j <;> first | exact a | exact b | exact c | exact absurd h (by decide)
  approach := (F.sequence C).2.1
  lead := C.lead
  left := C.left
  right := C.right

theorem sized (third : C.frame.Sized S.E S.R)
    (nearby : C.patch.cost F.second.I.hi.val ≤ S.E - 5*S.charge) :
    (F.roof C).Sized S.E S.R := by
  refine ⟨?_,?_⟩
  · intro i
    fin_cases i
    · exact F.first.sized
    · exact F.second.sized
    exact third
  change F.first.frame.A.cost F.origin.val + F.second.frame.A.cost F.first.frame.A.rear.lo +
    C.patch.cost F.second.frame.A.rear.lo ≤ S.E
  have a := F.first.cost
  have b := F.second.cost
  have : (F.first.I.lo.val : ℤ) - F.origin.val ≤ S.K := F.lead
  have : (F.second.I.lo.val : ℤ) - F.first.I.hi.val ≤ 2*S.K := F.bridge
  have := S.ample.2.1
  unfold GuardPair.cost at a b nearby ⊢
  omega

end Front
end TriAPX.Slots.GuardScale
