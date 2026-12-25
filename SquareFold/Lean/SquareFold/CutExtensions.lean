module

public import SquareFold.CutRanks
public import SquareFold.WideArcExtension
public import SquareFold.DozenExtension
public import SquareFold.SharedExtension
public import SquareFold.ArcExtension
public import SquareFold.TightExtension
public import SquareFold.MixedPlans

/-! Paid comparisons within the uniform crossing bound. -/
@[expose] public section

namespace SquareFold.Units
open SquareHP Middle Large
variable {w : Word} {s t : Finset (Idx w)} {v W : ℤ}

open Swing.Arcs

theorem wide_arc_witness_up (w : Word) (c : ℕ) :
    ∃ f : Slim w, WideArcPrices (arms w c).1 (arms w c).2 (Slim.score c f) := by
  have un : (arms w c).1 ∪ (arms w c).2 = selected w c := by
    unfold arms selected
    dsimp only
    split
    · rfl
    exact Finset.union_comm _ _
  have each (rev : Bool) :
      ∃ f : Slim w, Slim.score c f < 32 → Limited (Sites.board rev (selected w c)) 15 := by
    obtain ⟨f,h⟩ := limited_witness_up (Sites.board rev (selected w c)) 15
    refine ⟨Slim.restore rev f,fun low => h ?_⟩
    unfold Slim.score at low
    rw [Slim.restore_paid] at low
    change paid f (Drawing.readSites rev (selected w c)) < 32
    omega
  obtain ⟨f,h⟩ := each false
  obtain ⟨g,k⟩ := each true
  refine ⟨Slim.select c f g,fun rev low => ?_⟩
  rw [un]
  rw [Slim.select_score] at low
  cases rev
  · exact h (by omega)
  exact k (by omega)

end SquareFold.Units

namespace SquareFold.Units
open SquareHP Middle Large Swing.Arcs
variable {w : Word} {s t : Finset (Idx w)} {v W : ℤ}

theorem dozen_witness_up (w : Word) (c : ℕ) :
    ∃ f : Slim w, DozenPrices (arms w c).1 (arms w c).2 (Slim.score c f) := by
  have un : (arms w c).1 ∪ (arms w c).2 = selected w c := by
    unfold arms selected
    dsimp only
    split
    · rfl
    exact Finset.union_comm _ _
  have each (rev : Bool) :
      ∃ f : Slim w, Slim.score c f < 24 → Limited (Sites.board rev (selected w c)) 11 := by
    obtain ⟨f,h⟩ := limited_witness_up (Sites.board rev (selected w c)) 11
    refine ⟨Slim.restore rev f,fun low => h ?_⟩
    unfold Slim.score at low
    rw [Slim.restore_paid] at low
    change paid f (Drawing.readSites rev (selected w c)) < 24
    omega
  obtain ⟨f,h⟩ := each false
  obtain ⟨g,k⟩ := each true
  refine ⟨Slim.select c f g,fun rev low => ?_⟩
  rw [un]
  rw [Slim.select_score] at low
  cases rev
  · exact h (by omega)
  exact k (by omega)

end SquareFold.Units

namespace SquareFold.Units
open SquareHP Middle Large Swing.Arcs
variable {w : Word} {s t : Finset (Idx w)} {v W : ℤ}

theorem shared_witness_up (w : Word) (c : ℕ) :
    ∃ f : Slim w, SharedPrices (arms w c).1 (arms w c).2 (Slim.score c f) := by
  have un : (arms w c).1 ∪ (arms w c).2 = selected w c := by
    unfold arms selected
    dsimp only
    split
    · rfl
    exact Finset.union_comm _ _
  have each (rev : Bool) :
      ∃ f : Slim w, Slim.score c f < 23 → Swing.Near.Low (Sites.board rev (selected w c)) 11 := by
    obtain ⟨f,h⟩ := Swing.Near.witness_up (Sites.board rev (selected w c)) 11
    refine ⟨Slim.restore rev f,fun low => h ?_⟩
    unfold Slim.score at low
    rw [Slim.restore_paid] at low
    change (paid f (Drawing.readSites rev (selected w c)):ℤ) < 2*(11:ℤ)+1
    omega
  obtain ⟨f,h⟩ := each false
  obtain ⟨g,k⟩ := each true
  refine ⟨Slim.select c f g,fun rev low => ?_⟩
  rw [un]
  rw [Slim.select_score] at low
  cases rev
  · exact h (by omega)
  exact k (by omega)

end SquareFold.Units

namespace SquareFold.Units
open SquareHP Middle Large
variable {w : Word} {s t : Finset (Idx w)} {v W : ℤ}

open Swing.Arcs

theorem arc_witness_up (w : Word) (c : ℕ) :
    ∃ f : Slim w, ArcPrices (arms w c).1 (arms w c).2 (Slim.score c f) := by
  have un : (arms w c).1 ∪ (arms w c).2 = selected w c := by
    unfold arms selected
    dsimp only
    split
    · rfl
    exact Finset.union_comm _ _
  have each (rev : Bool) :
      ∃ f : Slim w, Slim.score c f < 27 → Short (Sites.board rev (selected w c)) := by
    obtain ⟨f,h⟩ := short_witness_up (Sites.board rev (selected w c))
    refine ⟨Slim.restore rev f,fun low => h ?_⟩
    unfold Slim.score at low
    rw [Slim.restore_paid] at low
    change paid f (Drawing.readSites rev (selected w c)) < 27
    omega
  obtain ⟨f,h⟩ := each false
  obtain ⟨g,k⟩ := each true
  refine ⟨Slim.select c f g,fun rev low => ?_⟩
  rw [un]
  rw [Slim.select_score] at low
  cases rev
  · exact h (by omega)
  exact k (by omega)

end SquareFold.Units

namespace SquareFold.Units
open SquareHP Middle Large Swing.Arcs
variable {w : Word} {s t : Finset (Idx w)} {v W : ℤ}

theorem tight_witness_up (w : Word) (c : ℕ) :
    ∃ f : Slim w, TightPrices (arms w c).1 (arms w c).2 (Slim.score c f) := by
  have un : (arms w c).1 ∪ (arms w c).2 = selected w c := by
    unfold arms selected
    dsimp only
    split
    · rfl
    exact Finset.union_comm _ _
  have each (rev : Bool) :
      ∃ f : Slim w, Slim.score c f < 25 → Swing.Near.Low (Sites.board rev (selected w c)) 12 := by
    obtain ⟨f,h⟩ := Swing.Near.witness_up (Sites.board rev (selected w c)) 12
    refine ⟨Slim.restore rev f,fun low => h ?_⟩
    unfold Slim.score at low
    rw [Slim.restore_paid] at low
    change (paid f (Drawing.readSites rev (selected w c)):ℤ) < 2*(12:ℤ)+1
    omega
  obtain ⟨f,h⟩ := each false
  obtain ⟨g,k⟩ := each true
  refine ⟨Slim.select c f g,fun rev low => ?_⟩
  rw [un]
  rw [Slim.select_score] at low
  cases rev
  · exact h (by omega)
  exact k (by omega)

end SquareFold.Units

namespace SquareFold
open SquareHP SquareFold.Units

namespace Units
theorem mixed_witness_up (w : Word) (c : ℕ) :
    ∃ f : Slim w, SharedPrices (arms w c).1 (arms w c).2 (Slim.score c f) ∧
      MixedPrices (arms w c).1 (arms w c).2 (Slim.score c f) := by
  have un : (arms w c).1 ∪ (arms w c).2 = selected w c := by
    unfold arms selected
    dsimp only
    split
    · rfl
    exact Finset.union_comm _ _
  have each (rev : Bool) :
      ∃ f : Slim w, ∀ W, Slim.score c f < W → Mixed.Low (Sites.board rev (selected w c)) W := by
    obtain ⟨f,h⟩ := Mixed.witness_up (Sites.board rev (selected w c))
    refine ⟨Slim.restore rev f,fun W low => h W ?_⟩
    unfold Slim.score at low
    rw [Slim.restore_paid] at low
    change (paid f (Drawing.readSites rev (selected w c)):ℤ) < W
    omega
  obtain ⟨f,h⟩ := each false
  obtain ⟨g,k⟩ := each true
  obtain ⟨u,p⟩ := shared_witness_up w c
  refine ⟨Slim.select c u (Slim.select c f g),?_⟩
  rw [Slim.select_score,Slim.select_score]
  refine ⟨fun rev low => p rev (by omega),fun rev W low => ?_⟩
  rw [un]
  cases rev
  · exact h W (by omega)
  exact k W (by omega)

end Units

namespace Plans
end Plans

end SquareFold
