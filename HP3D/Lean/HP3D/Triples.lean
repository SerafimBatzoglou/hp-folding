module

public import HP3D.DisjointPay

/-! Row-product formulas for a source, a target and a guard. Column offsets disappear. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

def same (d x : ℤ) : Move := ⟨false,d,x⟩
def triple (x y : ℤ) (a b c : Test) (z : Scene) :=
  sees a z ∧ sees b ((same 1 x).go z) ∧ sees c ((same 2 y).go z)

abbrev Rates := Test → ℝ
def freq (r : Rates) (i : Bool) (a : Test) := r (oriented i a)
def pairCost (a b : Test) (r : Rates) (i : Bool) := freq r i a * freq r (!i) b
def tripleCost (a b c : Test) (r : Rates) (i : Bool) := pairCost a b r i * freq r i c

open Query
variable (L : Limit) (x y u : ℤ) (a b c d : Test)

theorem pair_prob : prob L (meet (same 1 x) (sees a) (sees b)) =
    Sample.neutral (pairCost a b L.rate) := by
  let l : List Query := [⟨root,a⟩,⟨same 1 x,b⟩]
  have h : free l := by
    change [((false,0):Bool × ℤ),(false,1)].Nodup
    decide
  rw [prob_iff L _ (occurs l) (by
    filter_upwards [root_eq] with z e
    simp [occurs,l,asks,meet,e]),formula L h]
  apply congrArg Sample.neutral
  funext i
  simp [weight,rate,l,pairCost,freq,Move.scan,root,same]

theorem triple_prob : prob L (triple x y a b c) =
    Sample.neutral (tripleCost a b c L.rate) := by
  let l : List Query := [⟨root,a⟩,⟨same 1 x,b⟩,⟨same 2 y,c⟩]
  have h : free l := by
    change [((false,0):Bool × ℤ),(false,1),(false,2)].Nodup
    decide
  rw [prob_iff L _ (occurs l) (by
    filter_upwards [root_eq] with z e
    simp [occurs,l,asks,triple,e]),formula L h]
  apply congrArg Sample.neutral
  funext i
  simp [weight,rate,l,tripleCost,pairCost,freq,Move.scan,root,same,mul_assoc]

theorem upstream_prob : prob L (meet (same (-1) u) (triple x y a b c) (sees d)) =
    Sample.neutral (fun i => tripleCost a b c L.rate i * freq L.rate (!i) d) := by
  let l : List Query := [⟨root,a⟩,⟨same 1 x,b⟩,⟨same 2 y,c⟩,⟨same (-1) u,d⟩]
  have h : free l := by
    change [((false,0):Bool × ℤ),(false,1),(false,2),(false,-1)].Nodup
    decide
  rw [prob_iff L _ (occurs l) (by
    filter_upwards [root_eq] with z e
    simp [occurs,l,asks,triple,meet,e,and_assoc]),formula L h]
  apply congrArg Sample.neutral
  funext i
  simp [weight,rate,l,tripleCost,pairCost,freq,Move.scan,root,same,mul_assoc]

theorem restricted (z : Scene) : restrict (triple x y a b c) S z ↔
    triple x y (bothAt a oneNext) b c z := by
  simp only [restrict,triple,signal_and,S]
  tauto

end Scene
end
end HP3D.Profile
