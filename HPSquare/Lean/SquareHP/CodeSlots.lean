module

public import SquareHP.Grid
public import SquareHP.Windows

/-! Movement and number marks are indexed from the guard link. The
    guard link's zero-based index is G/2 - 1. -/
@[expose] public section
namespace SquareHP.Rails.Size
variable (s : Size)

def baseLink := s.guards/2 - 1
def pitch (l : ℕ) := if l = 10 then 3 else s.mobile
def countF (l : ℕ) := if l = 10 then s.groups else 4

theorem pitch_pos (l : ℕ) : 0 < s.pitch l := by
  unfold pitch
  split
  · decide
  · exact s.lower

theorem program_width {l : ℕ} (h : Program.Block l) :
    s.width l = s.guards + (39+33*s.countF l)*s.pitch l := by
  rcases h with rfl|rfl|rfl
  · simp [width,pitch,countF,anchor]
  · simp [width,pitch,countF,mobile,Nat.mul_comm]
  · simp [width,pitch,countF,anchor]

theorem code_inside {l : ℕ} (h : Program.Block l) {j u : ℕ} (a : j ≤ s.countF l) (b : u ≤ 3) :
    s.guards/2 ≤ codePos s.baseLink (s.pitch l) j u ∧
      codePos s.baseLink (s.pitch l) j u < s.width l - s.guards/2 := by
  have pos := s.pitch_pos l
  have lft := Nat.mul_le_mul_right (s.pitch l) (show 1 ≤ 18+33*j+u by omega)
  have rgt := Nat.mul_le_mul_right (s.pitch l) (show 18+33*j+u+1 ≤ 39+33*s.countF l by omega)
  rw [one_mul] at lft
  rw [Nat.add_mul,one_mul] at rgt
  rw [s.program_width h]
  unfold codePos baseLink
  omega

namespace Program
variable {s} (B : s.Program) (f : Fold B.schedule.tape.word)
  (low : 672*(s.ceiling-f.score) < s.mobile) {l : ℕ} (h : Block l)

theorem code_framed (r : Fin 5) :
    (B.grid f low h).Framed r s.baseLink (s.pitch l) (s.countF l) := by
  intro j a u b
  obtain ⟨x,y⟩ := s.code_inside h a b
  exact B.grid_find f low h r x y

theorem code_cost (r : Fin 5) :
    ((B.grid f low h).lost r s.baseLink (s.pitch l) (s.countF l)).card * s.pitch l ≤
    80*(B.loss f (l+1) + B.loss f (l+3)) := by
  have a := (B.grid f low h).lost_size _ _ _ (B.code_framed f low h r)
  have b := B.centers_size f low h
  omega

theorem rail_cheap (rail : l ≠ 10) (r : Fin 5) (j : ℕ) (hj : j ≤ 4) :
    4*(B.grid f low h).charge ((B.grid f low h).marks r s.baseLink (s.pitch l) j) < s.pitch l := by
  let G := B.grid f low h
  let J := G.lost r s.baseLink (s.pitch l) (s.countF l)
  by_contra! expensive
  have mem : j ∈ J := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by rw [countF,ite_eq_right rail]; omega),expensive⟩
  have bound : J.card * s.pitch l ≤ 80*(B.loss f (l+1) + B.loss f (l+3)) :=
    B.code_cost f low h r
  have pos := Nat.mul_le_mul_right (s.pitch l) (show 1 ≤ J.card from Finset.card_pos.mpr ⟨j,mem⟩)
  rw [one_mul] at pos
  have p : s.pitch l = s.mobile := ite_eq_right rail
  have d := B.local_loss f h
  omega

end Program
end SquareHP.Rails.Size
