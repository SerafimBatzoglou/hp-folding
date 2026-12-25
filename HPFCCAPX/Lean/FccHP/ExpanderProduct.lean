module

public import FccHP.ExpanderFibers

/-! Quantitative zig-zag estimate with squared contraction factors.
The large step moves fiber averages and permutes the errors. -/
@[expose] public section
namespace FccHP.Expander
open scoped BigOperators
variable {X I J Y : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype Y]

omit [Fintype X] in
theorem transported (G : Equiv.Perm (X × I)) (f : X × I → ℚ) :
    means (fun e => f (G e)) =
      fun x => walk G (means f) x + means (fun e => off f (G e)) x := by
  funext x
  unfold means walk off
  rw [avg_sub]
  exact (add_sub_cancel _ _).symm

theorem mean_rate {G : Equiv.Perm (X × I)} (large : Contracts G (1/16))
    (f : X × I → ℚ) (m : avg (means f) = 0) :
    energy (means (fun e => f (G e))) ≤ (1/8)*energy (means f) + 2*energy (off f) := by
  rw [transported]
  apply (energy_add _ _).trans
  have t := (means_le (fun e => off f (G e))).trans_eq (perm_energy G (off f))
  linarith only [large _ m,t]

theorem zig_contracts [Nonempty I] [Nonempty J] {G : Equiv.Perm (X × I)}
    {H : Equiv.Perm (I × J)} (large : Contracts G (1/16)) (small : Contracts H (1/64)) :
    Contracts (zig G H) (1/4) := by
  intro f m
  rw [zig_walk]
  let g := fun e => layer H f (G e)
  have z : avg (means (layer H f)) = 0 := by
    rw [layer_mean]
    exact (avg_prod f).symm.trans m
  have a : energy (means g) ≤ (1/8)*energy (means f) + 2*energy (off (layer H f)) := by
    rw [← layer_mean H f] -- rewrite the means term
    exact mean_rate large (layer H f) z
  have b : energy (layer H f) ≤ energy f := by
    have d := decompose (layer H f)
    rw [layer_mean] at d
    linarith only [d,decompose f,local_rate small f,nonneg (off f)]
  have c : energy g ≤ energy f := (perm_energy G (layer H f)).le.trans b
  have d := decompose (layer H g)
  rw [layer_mean] at d
  change energy (layer H g) ≤ _
  linarith only [a,c,d,decompose g,nonneg (means g),local_rate small g,local_rate small f,
    decompose f,nonneg (means f),nonneg (off f)]

end FccHP.Expander
