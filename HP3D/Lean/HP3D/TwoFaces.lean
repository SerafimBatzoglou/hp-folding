module

public import HP3D.Triples

/-! Events involving two rows on one face and two or three on the other. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

open Query
variable (L : Limit) (w : Way) (x y : ℤ) (a b c d e : Test)

def switch (w : Way) (i : Bool) := if w = .high then !i else i

theorem far_pair : prob L (meet (other w) (meet below (sees a) (sees b))
    (meet below (sees c) (sees d))) =
    Sample.neutral (fun i => pairCost a b L.rate i * pairCost c d L.rate (switch w i)) := by
  let l : List Query := [⟨root,a⟩,⟨below,b⟩,⟨other w,c⟩,⟨(other w).join below,d⟩]
  have h : free l := by
    change [((false,0):Bool × ℤ),(false,1),(true,(other w).dz),(true,(other w).dz + -1)].Nodup
    cases w <;> decide
  rw [prob_iff L _ (occurs l) (by
    filter_upwards [root_eq,(other w).combine below] with z v p
    simp [occurs,l,asks,meet,v,p,and_assoc]),formula L h]
  apply congrArg Sample.neutral
  funext i
  cases w <;> simp [weight,rate,l,pairCost,freq,Move.scan,Move.join,root,other,below,
    switch,mul_assoc]

theorem far_triple : prob L (meet (other w) (triple x y a b c) (meet below (sees d) (sees e))) =
    Sample.neutral (fun i => tripleCost a b c L.rate i * pairCost d e L.rate (switch w i)) := by
  let l : List Query := [⟨root,a⟩,⟨same 1 x,b⟩,⟨same 2 y,c⟩,
    ⟨other w,d⟩,⟨(other w).join below,e⟩]
  have h : free l := by
    change [((false,0):Bool × ℤ),(false,1),(false,2),(true,(other w).dz),
      (true,(other w).dz + -1)].Nodup
    cases w <;> decide
  rw [prob_iff L _ (occurs l) (by
    filter_upwards [root_eq,(other w).combine below] with z v p
    simp [occurs,l,asks,triple,meet,v,p,and_assoc]),formula L h]
  apply congrArg Sample.neutral
  funext i
  cases w <;> simp [weight,rate,l,pairCost,tripleCost,freq,Move.scan,Move.join,root,other,
    below,same,switch,mul_assoc]

end Scene
end
end HP3D.Profile
