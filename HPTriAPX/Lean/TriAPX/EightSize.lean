module
public import TriAPX.EightOrder

/-! Discharge all the local metric hypotheses from the positions of
eight triples in the host word, in either reading direction. -/
@[expose] public section
namespace TriAPX.Slots.Outer
open Eight
variable {T E : ℤ} {α : Type} [Fintype α] {B : Triples α}
  (A : Outer 1 T) (I : A.slideText.Insert B)

def earlierTime (a b : Idx B.word) := if I.rev then I.read b else I.read a
def laterTime (a b : Idx B.word) := if I.rev then I.read a else I.read b

theorem pair_times (j : Fin 4) {a b : Idx B.word}
    (p : a ∈ block B.word (A.localPair I j).u)
    (q : b ∈ block B.word (A.localPair I j).v) :
    A.window (visit false j false) (A.earlierTime I a b) ∧
    A.window (visit false j true) (A.laterTime I a b) := by
  have u := A.block_window I (i := visit I.rev j false) p
  have v := A.block_window I (i := visit I.rev j true) q
  unfold earlierTime laterTime
  cases eq : I.rev
  · rw [eq] at u v
    exact ⟨u,v⟩
  rw [eq] at u v
  exact ⟨v,u⟩

theorem a_times {a b : Idx B.word}
    (p : a ∈ block B.word (A.item I).A.u) (q : b ∈ block B.word (A.item I).A.v) :
    A.window 1 (A.earlierTime I a b) ∧ A.window 7 (A.laterTime I a b) :=
  A.pair_times I 0 p q

theorem b_times {c e : Idx B.word}
    (p : c ∈ block B.word (A.item I).B.u) (q : e ∈ block B.word (A.item I).B.v) :
    A.window 4 (A.earlierTime I c e) ∧ A.window 6 (A.laterTime I c e) :=
  A.pair_times I 1 p q

theorem item_duration : ((A.item I).hi.val : ℤ) - (A.item I).lo.val = A.slide.len :=
  I.width.trans A.slide_traces.length

theorem sized (tol : 8*A.S.K ≤ E) (large : 10^18*E ≤ A.S.R) : (A.item I).Sized E A.S.R := by
  have k := A.scale
  have t := A.budget_pos
  have low : 10 ≤ E := by omega
  have w : (I.hi.val : ℤ) - I.lo.val = A.slide.len := A.item_duration I
  refine ⟨low,large,?_,?_,?_⟩
  · intro a p b q
    obtain ⟨x,y⟩ := A.a_times I p q
    have h := A.a_span x y
    change I.lo.val ≤ a.val ∧ b.val ≤ I.hi.val ∧ (a.val : ℤ)-I.lo.val+1+(I.hi.val-b.val : ℤ) ≤ E
    simp only [earlierTime,laterTime,Triples.Insert.read] at h
    split_ifs at h <;> omega
  · intro a p b q c u e v
    obtain ⟨x,y⟩ := A.a_times I p q
    obtain ⟨z,f⟩ := A.b_times I u v
    have h := A.boundary_budget x y z f
    simp only [earlierTime,laterTime,Triples.Insert.read] at h
    split_ifs at h <;> omega
  intro c u e v
  obtain ⟨z,f⟩ := A.b_times I u v
  have h := A.volume_budget (E := E) z f (by omega)
  simp only [earlierTime,laterTime,Triples.Insert.read] at h
  split_ifs at h <;> omega

end TriAPX.Slots.Outer
