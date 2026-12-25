module

public import HP3D.SixExit

/-! Split at a real H-to-H gap. Its polar run can have arbitrary length. The two exterior rays use the two central levels only. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

open Returns Columns Parse Accounts
noncomputable section
namespace Pads

def seam : Set Cell := {p | p 0 ≤ -2 ∧ (p 1=0 ∨ p 1=1) ∧ p 2=0}
def root (f : Bool) := pt (-2) (if f then 1 else 0) 0

theorem polar (m : ℕ) (D : Finset Site) :
    Built [m] seam (root true) (root false) 3 ∅ D 0 := by
  let d := pt (-1) 0 0
  have p : Ports (root true) (root false) d := by
    exact ⟨by unfold Step Adj d; decide,by unfold Step Adj root; decide,
      .inl (by unfold Step Adj d root; decide),ray_apart 1 (by decide) rfl⟩
  have g := p.connect (Lower.span [m]) (by simp [Lower.span,body])
  apply keep
  apply (endpoints _ g).mono _ le_rfl (empty_subset _)
  rintro u (⟨i,rfl⟩|⟨i,rfl⟩) <;> simp [seam,ray,d,root]

def outside (w : ℕ) (f : Bool) : ℤ := if f then -2 else (w:ℤ)+1
def entry (w : ℕ) (f : Bool) : Tip :=
  ⟨outside w f,0,0,outside w f,by decide⟩

def safe (w : ℕ) (f : Bool) (v : Cell) :=
  0 ≤ v 1 ∧ (v 1=0 → v 2=0 → if f then -2 ≤ v 0 else v 0 ≤ (w:ℤ)+1)

def zone (n : ℕ) (f : Bool) (h : ℤ) : Set Cell := {p |
  (if f then 1 ≤ p 1 else p 1 ≤ 0) ∧
  (if f then h ≤ p 2 ∧ p 2 < n else 0 ≤ p 2 ∧ p 2 ≤ -h) ∧
  (p ∈ seam → p=root f)}

theorem begin_at (w : ℕ) (f : Bool) :
    (Prism.place w f).pos (entry w f).start = root f := by
  apply extCell <;> cases f <;> simp [Prism.place,Frame.pos,entry,Tip.start,outside,root]; omega

theorem in_zone {w n : ℕ} {f : Bool} {h : ℤ} {p : Cell}
    (r : safe w f p) (a : h ≤ p 2)
    (b : if f then p 2 < n else p 2 ≤ 0) :
    (Prism.place w f).pos p ∈ zone n f h := by
  cases f <;> simp only [zone,Set.mem_ofPred_eq,Prism.place,Frame.pos,root,
    Bool.false_eq_true,ite_false,ite_true,Pi.sub_apply,Pi.add_apply,px,py,pz,seam,safe] at * <;>
    refine ⟨by omega,by omega,fun e => ?_⟩ <;> apply extCell <;> simp <;> omega

end Pads
end

end Tiles

end HP3D.Profile.Runs
