module

public import SquareFold.PairedEnds

/-! Break ties in the directional mark count by fewer fully marked
Y doubles. If the link bound fails, the actual edge count is strict. -/
@[expose] public section
namespace SquareFold.Units
open SquareHP
variable {w : Word}

def fullY (s t : Finset (Idx w)) (rev : Bool) : ℤ :=
  (both (Y rev t) (X rev s)).card

theorem flip_X (rev : Bool) (s : Finset (Idx w)) :
    X (!rev) s = reflect 0 (X rev s) := by
  ext x
  simp only [reflected,X,Finset.mem_image]
  exact exists_congr fun i => and_congr_right fun _ => by cases rev <;> simp [coord]; omega

theorem flip_Y (rev : Bool) (s : Finset (Idx w)) :
    Y (!rev) s = reflect (-2) (Y rev s) := by
  rw [Y,flip_X,Y]
  ext x
  rw [reflected,reflected,reflected,reflected]
  rw [show 0-(-1-x)= -1-(-2-x) by omega]

theorem full_sum (s t : Finset (Idx w)) (r : Bool) (k : 2*(units t:ℤ)-t.card = 0) :
    fullY s t r + fullY s t (!r) + (Bonus.longD (X r s) (Y r t)).card ≤
      2*((s.card:ℤ)-units s) := by
  have a := two_readings (X r s) (Y r t) (by rw [Y_count,Y_card]; omega)
  have b := pair_count (X r s)
  rw [X_count,X_card] at b
  unfold fullY
  rw [flip_X,flip_Y]
  omega

theorem choose_reading (s t : Finset (Idx w)) :
    ∃ r, most s t = population s t r ∧
      (2*(units t:ℤ)-t.card = 0 →
        2*((s.card:ℤ)-units s) < 2*fullY s t r + (Bonus.longD (X r s) (Y r t)).card →
        ((edges s t).card:ℤ) < 2*most s t) := by
  have split : population s t false + population s t true = ((edges s t).card:ℤ) := by
    unfold population
    rw [← Nat.cast_add,edge_count]
  unfold most
  rcases lt_trichotomy (population s t false) (population s t true) with a|a|a
  · exact ⟨true,by omega,fun _ _ => by omega⟩
  · rcases le_total (fullY s t false) (fullY s t true) with h|h
    · refine ⟨false,by omega,fun k bad => ?_⟩
      have b := full_sum s t false k
      simp only [Bool.not_false] at b
      omega
    refine ⟨true,by omega,fun k bad => ?_⟩
    have b := full_sum s t true k
    simp only [Bool.not_true] at b
    omega
  exact ⟨false,by omega,fun _ _ => by omega⟩

end SquareFold.Units
