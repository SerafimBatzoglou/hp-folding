module

public import FccHP.ExpanderCount
public import FccHP.ExpanderVariance

/-! Uniform averages along lines through a point give commuting
orthogonal projections. The proof uses only translation invariance. -/
@[expose] public section
namespace FccHP.Expander
variable (K : Type) [Field K] [Fintype K] {V I : Type} [AddCommGroup V] [Module K V]

def line (v : V) (f : V → ℚ) (x : V) : ℚ :=
  avg (fun t : K => f (x+t • v))

theorem line_move (v : V) (f : V → ℚ) (x : V) (t : K) :
    line K v f (x+t • v) = line K v f x := by
  unfold line
  rw [← avg_equiv (Equiv.addLeft t) (fun s : K => f (x+s • v))]
  simp [add_smul,add_assoc]

theorem line_twice (v : V) (f : V → ℚ) : line K v (line K v f) = line K v f := by
  funext x
  change avg (fun t : K => line K v f (x+t • v)) = _
  simp only [line_move,avg_const]

theorem line_comm (v w : V) (f : V → ℚ) :
    line K v (line K w f) = line K w (line K v f) := by
  funext x
  unfold line
  rw [avg_comm]
  simp only [add_right_comm x]

variable [Fintype V]

theorem line_mean (v : V) (f : V → ℚ) : avg (line K v f) = avg f := by
  unfold line
  rw [avg_comm]
  have t (s : K) : avg (fun x => f (x+s • v)) = avg f := avg_equiv (Equiv.addRight _) f
  simp only [t,avg_const]

theorem line_split (v : V) (f : V → ℚ) :
    energy (line K v f) + energy (fun x => f x - line K v f x) = energy f := by
  have e : line K v (fun x => line K v f x * f x) = fun x => (line K v f x)^2 := by
    funext x
    change avg (fun t : K => line K v f (x+t • v) * f (x+t • v)) = _
    simp only [line_move,avg_scale,sq]
    rfl
  rw [energy_diff,← line_mean K v (fun x => line K v f x * f x),e]
  unfold energy
  ring

def directions (d : I → V) : Projections V I where
  op i := line K (d i)
  preserves i := line_mean K (d i)
  sub _ _ _ := funext (fun _ => avg_sub _ _)
  commute i j := line_comm K (d i) (d j)
  twice i := line_twice K (d i)
  split i := line_split K (d i)

end FccHP.Expander
