module

public import SquareHP.Stems
public import SquareHP.IntendedScore

/-! The three kinds of serpentine inner paths with their actual
    programmed lengths. Both overhang directions are covered. -/
@[expose] public section
namespace SquareHP.Draw
namespace Run

theorem active_inner {z h : ℕ} {l : ℤ} (hz : 118 < z) (even : z%2 = 0)
    (ends : l ≤ 0 ∧ 2 ≤ l+z) :
    Run (0,-1) (118,-1) (z^2+118+2*h+2+1) (inner 118 (h+1) (l+1) z z) := by
  let a := (-l).toNat
  have u := edge (l+1) (↑(h+1:ℕ)) a
    (show a+1 < z by unfold a; omega) (show 2 ≤ z by omega) even
  rw [show l+1+a = 1 by unfold a; omega,show (1:ℤ)+1 = 2 by rfl] at u
  have b := detour (show 3 ≤ 118 by decide) u
  rw [sq,show z*z+118+2*h+2+1 = 118+2*(h+1)+z*z+1 by omega]
  exact b

theorem mark_inner {V : ℕ} (h : Rails.Legal V) :
    Run (0,-1) (V,-1) (V^2-V+1) (inner V 0 1 (V-2) V) := by
  obtain ⟨a,b⟩ := h
  have u := edge 1 (↑(0:ℕ)) 0 (show 0+1 < V-2 by omega) (show 2 ≤ V by omega) (by omega)
  simp only [Nat.cast_zero,add_zero,show (1:ℤ)+1 = 2 by rfl] at u
  have e : (V-2)*V = V*V-2*V := Nat.sub_mul _ _ _
  have c := Nat.mul_le_mul_right V a
  rw [sq,show V*V-V+1 = V+2*0+(V-2)*V+1 by omega]
  exact detour (show 3 ≤ V by omega) (s := 0) u

theorem wall_inner {S : ℕ} (h : Rails.Legal S) :
    Run (0,-1) (S,-1) (S^2+1) (inner S 0 1 (S-1) S) := by
  obtain ⟨a,b⟩ := h
  have u := corner 1 (↑(0:ℕ)) (show 2 ≤ S-1 by omega) (show 0 < S by omega) b
  have e : (S-1)*S = S*S-1*S := Nat.sub_mul _ _ _
  have c := Nat.mul_le_mul_right S a
  rw [sq,show S*S+1 = S+2*0+(S-1)*S+1 by omega]
  exact detour (show 3 ≤ S by omega) (s := 0) u

end Run
end SquareHP.Draw
