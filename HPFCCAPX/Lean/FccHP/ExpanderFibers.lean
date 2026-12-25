module

public import FccHP.ExpanderZig

/-! Split a function on a product into the average on each fiber and
a residual of zero mean. One small step preserves the first part. -/
@[expose] public section
namespace FccHP.Expander
open scoped BigOperators
variable {X I J Y : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype Y]

def means (f : X × I → ℚ) (x : X) := avg (fun i => f (x,i))
def off (f : X × I → ℚ) (e : X × I) := f e - means f e.1

theorem energy_rows (f : X × I → ℚ) :
    energy f = avg (fun x => energy (fun i => f (x,i))) := avg_prod _

theorem decompose [Nonempty I] (f : X × I → ℚ) :
    energy (off f) + energy (means f) = energy f := by
  rw [energy_rows,energy_rows f]
  unfold energy
  rw [← avg_add]
  apply congrArg avg
  funext x
  exact variance (fun i => f (x,i))

theorem means_le (f : X × I → ℚ) : energy (means f) ≤ energy f := by
  rw [energy_rows f]
  exact avg_le (fun x => avg_sq (fun i => f (x,i)))

omit [Fintype X] in
theorem off_zero [Nonempty I] (f : X × I → ℚ) (x : X) :
    avg (fun i => off f (x,i)) = 0 := by
  unfold off
  dsimp only
  rw [avg_sub,avg_const]
  exact sub_self _

omit [Fintype X] in
theorem layer_mean [Nonempty J] (H : Equiv.Perm (I × J)) (f : X × I → ℚ) :
    means (layer H f) = means f :=
  funext (fun x => walk_mean H (fun i => f (x,i)))

omit [Fintype X] in
theorem layer_off [Nonempty J] (H : Equiv.Perm (I × J)) (f : X × I → ℚ) :
    off (layer H f) = layer H (off f) := by
  funext e
  rw [off,layer_mean]
  unfold layer walk off
  dsimp only
  rw [avg_sub,avg_const]

theorem local_rate [Nonempty I] [Nonempty J] {H : Equiv.Perm (I × J)}
    (small : Contracts H (1/64)) (f : X × I → ℚ) :
    energy (off (layer H f)) ≤ (1/64)*energy (off f) := by
  rw [layer_off,energy_rows,energy_rows (off f),← avg_scale]
  apply avg_le
  intro x
  exact small (fun i => off f (x,i)) (off_zero f x)

end FccHP.Expander
