module

public import SquareHP.Bands

/-! Long spacers in the twenty-one-row tape give the hypotheses for the
    incidence forest. The initial and final spacers count as gaps too. -/
@[expose] public section
namespace SquareHP.Rails.Size.Schedule
variable {s : Size} (P : s.Schedule)

structure Separated : Prop where
  initial : P.kept.card^2 < P.lead
  later : ∀ t, t < 21 → P.kept.card^2 < P.join t

def edgeTime : ℕ → ℕ
  | 0 => 0
  | t+1 => P.lastTime t

theorem end_time : P.firstTime 21 + 1 = P.tape.word.length := by
  rw [firstTime,s.all_count,P.tape.length]

def gap (h : P.Separated) (t : ℕ) (ht : t ≤ 21) : Gap P.tape.word P.kept.card where
  start := P.edgeTime t
  stop := P.firstTime t
  valid := by
    rw [← P.end_time]
    exact Nat.lt_succ_of_le (P.tape.mono (s.start_mono ht))
  long := by
    cases t with
    | zero =>
      rw [edgeTime,firstTime,s.start_zero,P.tape.tick_zero,Nat.sub_zero]
      exact h.initial
    | succ t =>
      rw [edgeTime,firstTime,P.join_time ht,lastTime,Nat.add_sub_cancel_left]
      exact h.later t ht

theorem separates {h : P.Separated} {t : ℕ} {ht : t ≤ 21} {u : ℕ}
    (hu : (P.gap h t ht).Contains u) {i : Idx P.tape.word} (hi : i ∈ hs P.tape.word) :
    u < i.val ↔ t ≤ (P.label i).val := by
  obtain ⟨lo,up⟩ := P.bounds hi
  have e : P.edgeTime t ≤ u := hu.1
  have b : u < P.firstTime t := hu.2
  constructor
  · intro lt
    by_contra! bad
    cases t with
    | zero => omega
    | succ t =>
      rw [edgeTime] at e
      have d : P.lastTime (P.label i).val ≤ P.lastTime t :=
        P.tape.mono (Nat.sub_le_sub_right (s.start_mono bad) _)
      omega
  · intro le
    exact b.trans_le ((P.tape.mono (s.start_mono le)).trans lo)

noncomputable def arms (h : P.Separated) : Arms P.tape.word 21 where
  label := P.label
  base t := P.firstTime t.val
  kept := P.kept
  covers _ hi := P.covers hi
  before t := P.gap h t.val t.isLt.le
  afterGap t := P.gap h (t.val+1) t.isLt
  brackets := by
    intro t u v hu hv
    have high : u < P.firstTime t.val := hu.2
    have low : P.lastTime t.val ≤ v := hv.1
    refine ⟨high.le.trans ((P.endpoints _).trans low),?_⟩
    intro i hi
    have a := P.separates hu hi
    have b := P.separates hv hi
    rw [← Fin.val_inj]
    omega

def core := (∑ j ∈ Finset.range 21, P.span j) + (∑ j ∈ Finset.range 20, P.join j) + 1

theorem core_size : P.tape.tick (s.firstH+s.secondH-1) + 1 = P.lead + P.core := by
  have e := P.elapsed (t := 21) le_rfl
  rw [show P.firstTime 21 = P.tape.tick (s.firstH+s.secondH-1) + P.join 20 by
        rw [firstTime,P.join_time (show 20 < 21 by decide),s.all_count],
      Finset.sum_range_succ P.join 20] at e
  unfold core
  omega

theorem tailed (a : P.core^2 < P.lead) (b : P.core^2 < P.join 20) :
    Tailed P.tape.word := by
  have u := s.positive
  have e : s.firstH+s.secondH-1+1 = s.start (20+1) := by rw [s.all_count]; omega
  exact P.tape.tailed (L := P.core) (by omega) P.core_size.le a
    (by change P.core^2 < P.distance _; rw [P.at_end (by decide) e]; exact b)

end SquareHP.Rails.Size.Schedule
