module

public import FccHP.ExpanderWalk

/-! Center the indicator of a minority color and count its energy
and squared differences exactly. -/
@[expose] public section
namespace FccHP.Expander
open scoped BigOperators
variable {X I J Y : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype Y]

def bit (u : X → Bool) (b : Bool) (x : X) : ℚ := if u x = b then 1 else 0

theorem bit_mean (u : X → Bool) (b : Bool) :
    (Fintype.card X : ℚ)*avg (bit u b) = (color u b).card := by
  rw [avg,Fintype.card_mul_expect]
  simp [bit,color]

theorem bit_energy (u : X → Bool) (b : Bool) : energy (bit u b) = avg (bit u b) := by
  unfold energy
  apply congrArg avg
  funext x
  simp [bit]

def centered (u : X → Bool) (b : Bool) (x : X) := bit u b x - avg (bit u b)

theorem centered_zero [Nonempty X] (u : X → Bool) (b : Bool) : avg (centered u b) = 0 := by
  unfold centered
  rw [avg_sub,avg_const,sub_self]

theorem crossing (P : Equiv.Perm (X × I)) (u : X → Bool) (b : Bool) :
    (Fintype.card X:ℚ)*Fintype.card I *
      energy (fun e => centered u b e.1 - centered u b (P e).1) = (boundary P u).card := by
  rw [← Nat.cast_mul,← Fintype.card_prod,energy,avg,Fintype.card_mul_expect,boundary,
    ← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro e _
  simp only [centered,sub_sub_sub_cancel_right,bit]
  cases u e.1 <;> cases u (P e).1 <;> cases b <;> norm_num

end FccHP.Expander
