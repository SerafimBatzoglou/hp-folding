module

public import HP3D.RunPrices

/-! Generators for the return-price inequalities in AVAILABILITY and FOURTH_RUN. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical
noncomputable section

def outside (x y z : ℝ) : Price
  | .gap => x
  | .plain => y
  | .streak => z
  | .run _ => 0

def inside (p : ℕ → ℝ) : Price
  | .run m => p m
  | _ => 0

def G := outside 1 0 0
def R := outside 0 1 1
def F := outside 0 0 1
def E := inside (fun m => (m:ℝ)-2)
def H := G+R+E
def T := inside (fun _ => 1)
def D := inside (fun m => if 4 ≤ m then 1 else 0)

variable (L : Limit)

theorem outer (x y z : ℝ) :
    Pays L (outside x y z)
      (L.stats.G*x + (L.stats.R-L.stats.F)*y + L.stats.F*z) := by
  apply tendsto_const_nhds.congr'
  apply Eventually.of_forall
  intro t
  have s : selected (outside x y z) = fun _ => 0 := by funext m; simp [selected,outside]
  simp only [cost,total,s]
  simp [outside]

theorem gaps : Pays L G L.stats.G := by simpa [G] using outer L 1 0 0
theorem groups : Pays L R L.stats.R := by simpa [R] using outer L 0 1 1
theorem streaks : Pays L F L.stats.F := by simpa [F] using outer L 0 0 1

theorem in_cost (t : Sample) (p : ℕ → ℝ) :
    cost L t (inside p) = total (list t) (inside p) / t.len := by simp [cost,inside]

theorem residual : Pays L E (1-L.stats.G-L.stats.R) := by
  apply (excess_rate L).congr'
  apply Eventually.of_forall
  intro t
  simp only [E,in_cost,normCount]
  congr 1
  unfold excess total
  induction list t with
  | nil => simp
  | cons m l ih =>
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,ih]
    by_cases h : 3 ≤ m
    · simp [selected,inside,h,Nat.cast_sub (show 2 ≤ m by omega)]
    simp [selected,h,show m-2 = 0 by omega]

theorem unit : Pays L H 1 := by
  have h := ((gaps L).add (groups L)).add (residual L)
  rwa [show L.stats.G+L.stats.R+(1-L.stats.G-L.stats.R) = 1 by ring] at h

theorem trips : Pays L T (L.stats.R-L.stats.Y) := by
  apply (active_rate L).congr'
  apply Eventually.of_forall
  intro t
  simp only [T,in_cost,normCount,tally]
  congr 1
  unfold total
  induction list t with
  | nil => simp
  | cons m l ih =>
    simp only [List.map_cons,List.sum_cons,List.countP_cons,Nat.cast_add,ih]
    by_cases h : 3 ≤ m <;> simp [selected,inside,active,h,add_comm]

theorem fours : Pays L D L.stats.d := by
  apply (many_rate L).congr'
  apply Eventually.of_forall
  intro t
  simp only [D,in_cost,normCount,tally]
  congr 1
  unfold total
  induction list t with
  | nil => simp
  | cons m l ih =>
    simp only [List.map_cons,List.sum_cons,List.countP_cons,Nat.cast_add,ih]
    by_cases h : 4 ≤ m
    · simp [selected,inside,many,h,show 3 ≤ m by omega,add_comm]
    simp [selected,inside,many,h]

def line (p α ρ μ β η : ℝ) : Price :=
  (1/100000:ℝ) • (p • H - α • (G+R) + ρ • R - μ • T + β • F - η • D)

theorem returns (p α ρ μ β η : ℝ) :
    Pays L (line p α ρ μ β η) (L.stats.returnPrice p α ρ μ β η) := by
  have h := (((((unit L).scale p).sub (((gaps L).add (groups L)).scale α)).add
    ((groups L).scale ρ)).sub ((trips L).scale μ)).add ((streaks L).scale β)
  unfold line Stats.returnPrice
  simpa only [div_eq_inv_mul,mul_one] using (h.sub ((fours L).scale η)).scale (1/100000)

end
end HP3D.Profile.Runs
