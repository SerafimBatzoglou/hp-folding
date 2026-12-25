module

public import SquareFold.FiniteIndex

/-! Match the numerical cutoff to both possible names for the
populations in an actual selected word. Keep the extra hypotheses
for the special unpadded cycle tests only in the detailed part. -/
@[expose] public section
namespace SquareFold
open SquareHP Large

namespace Middle
variable {w : Word} {i : Fin 292}

def Populations (w : Word) (c : ℕ) (N L : ℤ) :=
  let x : ℤ := (leftSites w c).card
  let y : ℤ := (rightSites w c).card
  (N=x ∧ L=y) ∨ (N=y ∧ L=x)

theorem entry_bounds (i : Fin 292) : 61 ≤ (entry i).1 ∧ 22 ≤ (entry i).2 := by
  simp only [entry]
  split_ifs <;> simp only [firstCap] <;> omega

theorem parameters {N L : ℤ} (fit : (entry i).1 ≤ cap w)
    (pop : Populations w (entry i).1 N L) (ok : easy i = true) :
    test (((entry i).1-1:ℕ)/2:ℕ) N L (2*((entry i).2:ℤ)-1) = true := by
  have b := (entry_bounds i).1
  have sizes' := sizes fit
  simp only [Populations,sizes'.1,sizes'.2] at pop
  have cast : (↑(((entry i).1-1)/2:ℕ) : ℤ) = ((entry i).1-1:ℤ)/2 := by omega
  have cast' : (↑((entry i).1/2:ℕ) : ℤ) = ((entry i).1:ℤ)/2 := by omega
  simp only [easy,Bool.and_eq_true] at ok
  rcases pop with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [cast,cast']
    exact ok.1
  rw [cast,cast']
  exact ok.2

theorem earned {N L : ℤ} (fit : (entry i).1 ≤ cap w)
    (pop : Populations w (entry i).1 N L) (ok : easy i = true)
    (f : Fold w)
    (s : Ledger (((entry i).1-1:ℕ)/2:ℕ) N L (max 2 (paid f (selected w (entry i).1) : ℤ))) :
    (entry i).2 ≤ paid f (selected w (entry i).1) := by
  have := score (parameters fit pop ok) s
  have := (entry_bounds i).2
  omega

end Middle

namespace Plans
variable {p : Plans}

def General (p : Plans) : Prop :=
  ∀ (i : Fin 292), SquareFold.Middle.easy i = true →
  ∀ w, (entry i).1 ≤ cap w →
    let c := (entry i).1
    ∃ N L : ℤ, SquareFold.Middle.Populations w c N L ∧
      Nonempty (Ledger ((c-1)/2:ℕ) N L (max 2 (paid (p.middle w c) (selected w c) : ℤ)))

def Detailed (p : Plans) : Prop :=
  ∀ (i : Fin 292), SquareFold.Middle.easy i = false →
  ∀ w, (entry i).1 ≤ cap w →
    (special (entry i).1 → twoEnds w ∧ selected w (entry i).1 = hs w) →
    (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1)

theorem middle_of_split (general : p.General) (rest : p.Detailed) : p.Middle := by
  intro i w fit extra
  cases good : SquareFold.Middle.easy i with
  | false => exact rest i good w fit extra
  | true =>
    obtain ⟨N,L,pop,⟨s⟩⟩ := general i good w fit
    exact SquareFold.Middle.earned fit pop good _ s

end Plans
end SquareFold
