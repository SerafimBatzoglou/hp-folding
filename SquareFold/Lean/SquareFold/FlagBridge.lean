module

public import SquareFold.MiddleBridge
public import SquareFold.FlagTable

/-! Add the actual flag and incidence inequalities to the common
drawing ledger for the second group of requests. -/
@[expose] public section
namespace SquareFold
open Large SquareHP

namespace Middle

structure FlagLedger (m N L t : ℤ) extends Ledger m N L t where
  incidence : p ≤ L
  flag : flags N L (2*t+1) b a u

theorem flagged_score {m N L W t : ℤ} (ok : tested m N L (2*W-1) = true)
    (s : FlagLedger m N L t) : W ≤ t := by
  by_contra low
  have jlim := symmetric s.xs s.ys s.isolatedX s.isolatedY s.marked s.forward s.reverse
    s.adjustment s.inserts s.markedInserts₁ s.markedInserts₂
  have Lpos := (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1).2.1
  have bpos := s.cover
  have order := s.order
  have ht : 2*t+1 ≤ 2*W-1 := by omega
  have mono := mul_le_mul_of_nonneg_right ht (show 0 ≤ s.a+s.b by omega)
  have inc : v L (2*W-1) s.b s.a ≤ 4*s.p := by
    unfold v
    linarith only [s.align,s.split,mul_le_mul_of_nonneg_right ht (show 0 ≤ s.a by omega)]
  apply tested_excludes (u := s.u) ok s.cover s.order
  · refine ⟨?_,by linarith only [inc,s.incident],s.edges⟩
    unfold j
    linarith only [jlim,mono]
  · linarith only [inc,s.incidence]
  intro lt
  obtain ⟨i,z,lo,ord,lim,cost⟩ := s.flag lt
  refine ⟨i,z,lo,ord,by linarith only [lim,mono],?_⟩
  unfold v at cost ⊢
  linarith only [cost,mul_le_mul_of_nonneg_right ht (show 0 ≤ s.a by omega)]

theorem earned_flags {w : Word} {i : Fin 292} {N L : ℤ} (fit : (entry i).1 ≤ cap w)
    (pop : Populations w (entry i).1 N L) (ok : extra i = true) (f : Fold w)
    (s : FlagLedger (((entry i).1-1:ℕ)/2:ℕ) N L
      (max 2 (paid f (selected w (entry i).1) : ℤ))) :
    (entry i).2 ≤ paid f (selected w (entry i).1) := by
  have bounds := entry_bounds i
  have sizes' := sizes fit
  have test := passes ok
  simp only [Populations,sizes'.1,sizes'.2] at pop
  have cast : (↑(((entry i).1-1)/2:ℕ) : ℤ) = ((entry i).1-1:ℤ)/2 := by omega
  have cast' : (↑((entry i).1/2:ℕ) : ℤ) = ((entry i).1:ℤ)/2 := by omega
  have h : tested (((entry i).1-1:ℕ)/2:ℕ) N L (2*((entry i).2:ℤ)-1) = true := by
    simp only [pairTest,Bool.and_eq_true] at test
    rcases pop with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [cast,cast']
      exact test.1
    rw [cast,cast']
    exact test.2
  have := flagged_score h s
  omega

end Middle

namespace Plans
variable {p : Plans}

def Flagged (p : Plans) : Prop :=
  ∀ (i : Fin 292), SquareFold.Middle.extra i = true →
  ∀ w, (entry i).1 ≤ cap w →
    let c := (entry i).1
    ∃ N L : ℤ, SquareFold.Middle.Populations w c N L ∧
      Nonempty (SquareFold.Middle.FlagLedger ((c-1)/2:ℕ) N L
        (max 2 (paid (p.middle w c) (selected w c) : ℤ)))

def Profiles (p : Plans) : Prop :=
  ∀ (i : Fin 292), SquareFold.Middle.detailed i = true →
  ∀ w, (entry i).1 ≤ cap w →
    (special (entry i).1 → twoEnds w ∧ selected w (entry i).1 = hs w) →
    (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1)

theorem detailed_of_flags (flags : p.Flagged) (rest : p.Profiles) : p.Detailed := by
  intro i reg w fit extra
  cases good : SquareFold.Middle.extra i with
  | false => exact rest i (by simp [SquareFold.Middle.detailed,reg,good]) w fit extra
  | true =>
    obtain ⟨N,L,pop,⟨s⟩⟩ := flags i good w fit
    exact SquareFold.Middle.earned_flags fit pop good _ s

end Plans
end SquareFold
