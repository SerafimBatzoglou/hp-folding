module

public import SquareFold.DirectedLedger

@[expose] public section
namespace SquareFold
open SquareHP

namespace Middle

theorem chosen {w : Word} {i : Fin 292} {N L : ℤ} {depth : ℕ} {test : Filters.Test}
    (fit : (entry i).1 ≤ cap w) (pop : Populations w (entry i).1 N L)
    (ok : Filters.both test depth i = true) :
    Filters.checked test depth (((entry i).1-1:ℕ)/2:ℕ) N L (2*((entry i).2:ℤ)-1) = true := by
  have bounds := entry_bounds i
  have sizes' := sizes fit
  simp only [Populations,sizes'.1,sizes'.2] at pop
  have cast : (↑(((entry i).1-1)/2:ℕ) : ℤ) = ((entry i).1-1:ℤ)/2 := by omega
  have cast' : (↑((entry i).1/2:ℕ) : ℤ) = ((entry i).1:ℤ)/2 := by omega
  simp only [Filters.both,Bool.and_eq_true] at ok
  rcases pop with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [cast,cast']
    exact ok.1
  rw [cast,cast']
  exact ok.2

end Middle

namespace Plans
variable {p : Plans}

def Directed (p : Plans) : Prop :=
  ∀ (i : Fin 292), SquareFold.Middle.directed i = true →
  ∀ w, (entry i).1 ≤ cap w →
    let c := (entry i).1
    ∃ N L : ℤ, SquareFold.Middle.Populations w c N L ∧
      Nonempty (SquareFold.Middle.DirectedLedger ((c-1)/2:ℕ) N L
        (max 2 (paid (p.middle w c) (selected w c) : ℤ)))

def Finer (p : Plans) : Prop :=
  ∀ (i : Fin 292), SquareFold.Middle.finer i = true →
  ∀ w, (entry i).1 ≤ cap w →
    (special (entry i).1 → twoEnds w ∧ selected w (entry i).1 = hs w) →
    (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1)

theorem profiles_of_directed (dir : p.Directed) (rest : p.Finer) : p.Profiles := by
  intro i reg w fit extra
  cases good : SquareFold.Middle.directed i with
  | false => exact rest i (by simp [SquareFold.Middle.finer,reg,good]) w fit extra
  | true =>
    obtain ⟨N,L,pop,⟨s⟩⟩ := dir i good w fit
    have pass := SquareFold.Middle.chosen fit pop (SquareFold.Middle.directedCoverage good)
    have := SquareFold.Middle.directed_score pass s
    have := (SquareFold.Middle.entry_bounds i).2
    omega

end Plans
end SquareFold
