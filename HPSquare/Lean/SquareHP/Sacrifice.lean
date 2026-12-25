module

public import SquareHP.PaidPaths

/-! A changed token risks 438 ranks on each of the two odd mobile
    rows. The preceding endpoint is retained. These intervals never
    meet the guards or each other, even for successive tokens. -/
@[expose] public section
namespace SquareHP.Rails
namespace Size

def InBody (s : Size) (l j : ℕ) := s.guards/2 ≤ j ∧ j < s.width l-s.guards/2

namespace Plan
variable (P : Plan)

def risk (j : ℕ) := Finset.Icc (P.startRank 10 j) (P.endRank 10 (j+4))

theorem risk_card (j : ℕ) : (P.risk j).card = 438 := by
  rw [risk,Nat.card_Icc,P.span_width]
  omega

theorem risk_body {j a : ℕ} (valid : j+4 < P.size.groups) (h : a ∈ P.risk j) :
    P.size.InBody 10 a := by
  have lo := (P.limits mobileBlock (j := j) (show j < P.size.groups by omega)).1
  have hi := (P.limits mobileBlock (j := j+4) valid).2.2
  rw [risk,Finset.mem_Icc,startRank] at h
  unfold InBody
  omega

theorem risk_sep {j k : ℕ} (lt : j+5 ≤ k) : Disjoint (P.risk j) (P.risk k) := by
  have u : P.endRank 10 (j+4) < P.place 10 (29+33*k) :=
    P.place_lt 10 (show 43+33*(j+4) < 29+33*k by omega)
  apply Finset.disjoint_left.mpr
  intro i a b
  rw [risk,Finset.mem_Icc] at a
  rw [risk,Finset.mem_Icc,startRank] at b
  omega

end Plan
end Size

namespace Instance.Assignment
variable {A : Instance} (P : A.Assignment)

def sacrificed := P.wrong.biUnion (fun i => A.plan.risk (A.start i))

theorem disjoint :
    (↑P.wrong : Set ℕ).PairwiseDisjoint (fun i => A.plan.risk (A.start i)) := by
  intro i u j v ne
  have a := (Finset.mem_filter.mp u).1
  have b := (Finset.mem_filter.mp v).1
  have sep := A.catalog.separate i (A.token_mem a) j (A.token_mem b) ne
  rw [A.token_len a,A.token_len b] at sep
  rcases sep with h|h
  · exact A.plan.risk_sep h
  exact (A.plan.risk_sep h).symm

theorem risk_count : P.sacrificed.card = 438*P.wrong.card := by
  rw [sacrificed,Finset.card_biUnion P.disjoint]
  simp [A.plan.risk_card,mul_comm]

theorem within {a : ℕ} (h : a ∈ P.sacrificed) : A.s.InBody 10 a := by
  obtain ⟨i,u,v⟩ := Finset.mem_biUnion.mp h
  exact A.plan.risk_body (A.token_valid (Finset.mem_filter.mp u).1) v

end Instance.Assignment
end SquareHP.Rails
