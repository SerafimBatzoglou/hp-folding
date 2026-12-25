module

public import HP3D.SixSlots

/-! Recover every intervening string exactly by ordering the disjoint slot prefixes. All shifts work with the same reserves. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

open Returns Columns Parse Accounts Pads
noncomputable section
namespace Sweep

variable {t : Sample} {n s B P w : ℕ} {F : FaceRows (Fin n) t}
  {f : Bool} {a : Fin n → Fin s} {b : Gaps}

theorem Slots.route (g : Slots F f w B P b) (h : Prism.Fits w n f F a)
    (m : ℕ) (i : Fin n) (e : i.val+1+m=n) :
    ∃ (x t' y : Gaps) (j : Fin n), b=x++t'++y ∧ i.val*B+P ≤ x.length ∧
      P ≤ y.length+1 ∧ j.val+1=n ∧ Pads.Route F a w (dir n f) (Ici i) t' i j := by
  induction m generalizing i with
  | zero =>
    obtain ⟨x,y,r,l,u⟩ := g.place i
    rw [add_zero] at e
    have z := g.size
    rw [r,List.length_append,List.length_append,(Parse.oriented ..).2.2] at z
    rw [e] at u
    have t : Ici i = {i} := by ext j; rw [mem_Ici,mem_singleton]; omega
    exact ⟨x,_,y,i,r,l,by omega,e,by rw [t]; exact .one _⟩
  | succ m ih =>
    let j : Fin n := ⟨i.val+1,by omega⟩
    have u : j.val=i.val+1 := rfl
    obtain ⟨x,t',y,k,r,l,q,v,o⟩ := ih j (by omega)
    obtain ⟨p,z,d,b₀,b₁⟩ := g.place i
    rw [List.append_assoc] at r
    rw [u] at l
    have p₀ := g.safe
    have t : Ici i=insert i (Ici j) := by ext m; rw [mem_Ici,mem_insert,mem_Ici]; omega
    rcases List.append_eq_append_iff.mp (d.symm.trans r) with ⟨w',y',_⟩|⟨w',y',_⟩
    · rw [y',List.length_append,List.length_append,(Parse.oriented ..).2.2] at l
      have k₀ := g.short h i (!(dir n f i))
      have k₁ := g.short h j (dir n f j)
      have k₂ := span_le w'
      refine ⟨p,orient (dir n f i) (F.panel i).line.word++w'++t',y,k,?_,b₀,q,v,?_⟩
      · rw [r,y']
        simp
      rw [t]
      exact .cons w' o (by rw [mem_Ici]; omega) (g.near a u) (by omega)
    have j' := congrArg List.length y'
    rw [List.length_append,List.length_append,(Parse.oriented ..).2.2] at j'
    omega

theorem Slots.traverses (g : Slots F f w B P b) (h : Prism.Fits w n f F a) (d : 2 ≤ n) :
    Traverses F a w n f b := by
  let i : Fin n := ⟨0,by omega⟩
  obtain ⟨p,r,q,j,e,l,u,v,y⟩ := g.route h (n-1) i (by unfold i; simp; omega)
  have x : Ici i=univ := by ext m; simp [i]; exact Nat.zero_le m.val
  rw [x] at y
  have z : i.val=0 := rfl
  have t := g.short h i (dir n f i)
  have b := g.short h j (!(dir n f j))
  have := span_le p
  have := span_le q
  refine ⟨dir n f,i,j,p,r,q,e,y,rfl,?_,?_,by omega,by omega⟩
  · rw [g.atLevel,z]; cases f <;> simp [level,Prism.sign]
  rw [g.atLevel]; cases f <;> simp [level,Prism.sign] <;> omega

end Sweep
end

end Tiles

end HP3D.Profile.Runs
