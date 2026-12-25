module

public import SquareHP.Timing
public import SquareHP.Incidence

/-! The H-to-H intervals retained after removing the long joins and
    tails. Endpoints are included in the count of sites. -/
@[expose] public section
namespace SquareHP.Rails.Size.Schedule
variable {s : Size} (P : s.Schedule)

def firstTime (t : ℕ) := P.tape.tick (s.start t)
def lastTime (t : ℕ) := P.tape.tick (s.start (t+1)-1)
def span (t : ℕ) := P.lastTime t - P.firstTime t

theorem endpoints (t : ℕ) : P.firstTime t ≤ P.lastTime t := by
  have : s.start t < s.start (t+1) := s.strict_start (Nat.lt_succ_self t)
  exact P.tape.mono (by omega)

theorem recurrence {t : ℕ} (h : t < 21) :
    P.firstTime (t+1) = P.firstTime t + P.span t + P.join t := by
  rw [span,Nat.add_sub_of_le (P.endpoints _)]
  exact P.join_time h

theorem elapsed {t : ℕ} (h : t ≤ 21) :
    P.firstTime t = P.lead + ∑ j ∈ Finset.range t, P.span j + ∑ j ∈ Finset.range t, P.join j := by
  induction t with
  | zero => simp [firstTime,s.start_zero,tape]
  | succ t ih =>
    rw [P.recurrence h,ih (by omega),Finset.sum_range_succ,Finset.sum_range_succ]
    omega

theorem span_sum {t : ℕ} (h : t < 21) :
    P.span t = ∑ j ∈ Finset.range (s.width (row t)-1), P.intra (row t) j := by
  have hp := s.width_pos (row t)
  have e := P.interval (j := 0) (n := s.width (row t)-1) h (by omega)
  have r : s.start t + (s.width (row t)-1) = s.start (t+1)-1 := by
    rw [s.start_succ]; omega
  have g : s.start (t+1) - (s.width (row t)-1+1) = s.start t := by
    rw [s.start_succ]; omega
  simp only [time,Nat.zero_add,Nat.add_zero] at e
  unfold span lastTime firstTime
  by_cases ht : t < 11
  · simp only [ite_eq_left ht,r] at e
    rw [e,Nat.add_sub_cancel_left]
  · simp only [ite_eq_right ht,g] at e
    rw [e,Nat.add_sub_cancel_left]

def kept := (Finset.range 21).biUnion fun t => Finset.Icc (P.firstTime t) (P.lastTime t)

theorem kept_size : P.kept.card ≤ (∑ t ∈ Finset.range 21, P.span t) + 21 := by
  unfold kept
  apply Finset.card_biUnion_le.trans
  have e : (∑ t ∈ Finset.range 21, (P.span t + 1)) =
      (∑ t ∈ Finset.range 21, P.span t) + 21 := by rw [Finset.sum_add_distrib]; simp
  rw [← e]
  apply Finset.sum_le_sum
  intro t _
  rw [Nat.card_Icc,span]
  have := P.endpoints t
  omega

noncomputable def label (i : Idx P.tape.word) : Fin 21 := by
  letI := Classical.propDecidable (i ∈ hs P.tape.word)
  exact if h : i ∈ hs P.tape.word then
    ((Mark.site_bijective P.tape).2 ⟨i,h⟩).choose.arm else 0

theorem label_site (p : Mark s) : P.label (p.site P.tape).val = p.arm := by
  classical
  rw [label,dite_eq_left (p.site P.tape).property]
  exact congrArg Mark.arm ((Mark.site_bijective P.tape).1
    ((Mark.site_bijective P.tape).2 (p.site P.tape)).choose_spec)

theorem bounds {i : Idx P.tape.word} (hi : i ∈ hs P.tape.word) :
    P.firstTime (P.label i).val ≤ i.val ∧ i.val ≤ P.lastTime (P.label i).val := by
  obtain ⟨p,e⟩ := (Mark.site_bijective P.tape).2 ⟨i,hi⟩
  have h : (p.site P.tape).val = i := congrArg Subtype.val e
  rw [← h,P.label_site]
  exact ⟨P.tape.mono p.between.1,P.tape.mono (Nat.le_sub_one_of_lt p.between.2)⟩

theorem covers {i : Idx P.tape.word} (hi : i ∈ hs P.tape.word) :
    P.firstTime (P.label i).val ≤ i.val ∧
    ∀ t, P.firstTime (P.label i).val ≤ t → t ≤ i.val → t ∈ P.kept := by
  obtain ⟨a,b⟩ := P.bounds hi
  exact ⟨a,fun t h l => Finset.mem_biUnion.mpr ⟨(P.label i).val,
    Finset.mem_range.mpr (P.label i).isLt,Finset.mem_Icc.mpr ⟨h,l.trans b⟩⟩⟩

end SquareHP.Rails.Size.Schedule
