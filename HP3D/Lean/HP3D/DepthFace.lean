module

public import HP3D.DepthAcross

/-! One family of row translations for both faces. The two local coordinate frames meet at physical y coordinates zero and one. -/
@[expose] public section
namespace HP3D.Profile.Runs.Depth
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


noncomputable section

abbrev Index (n : ℕ) := Bool × Fin n

variable {n k W w s : ℕ} {p : ℕ → ℝ} {δ : ℝ}

def project (a : Index n → Fin s) (f : Bool) (i : Fin n) := a (f,i)
def line (r : Fin n → Row k) (f : Bool) (a : Fin n → Fin s) (i : Fin n) :=
  (r i).sites (1+(a i).val) (Sweep.level f i.val)
def face (r : Fin n → Row k) (f : Bool) (a : Fin n → Fin s) := univ.biUnion (line r f a)

def carried (w : ℕ) (r : Fin n → Row k) (f : Bool) (a : Index n → Fin s) :=
  (Prism.place (w+2) f).carry (face r f (project a f))

def central (f : Bool) (x z : ℤ) := site (pt x (if f then 1 else 0) z)
def localX (w : ℕ) (f : Bool) (x : ℤ) := if f then x else (w:ℤ)+1-x

theorem position (w : ℕ) (f : Bool) (x : ℤ) (i : ℕ) :
    (Prism.place (w+2) f).atSite (pointAt (localX w f x) (Sweep.level f i) 0)=central f x i := by
  rw [pointAt,← Frame.coord,central]
  apply congrArg site
  cases f <;> apply extCell <;>
    simp [Prism.place,Frame.pos,Sweep.level,localX,Prism.sign]; omega

theorem central_visible [NeZero s] {r : Fin n → Row k}
    (g : ∀ i, Ready p δ W w s (r i)) (i : Fin n) (f : Bool) {x : ℤ}
    (l : (s:ℤ) ≤ localX w f x) (h : localX w f x ≤ W) :
    Visible δ (p 0) (f,i) (carried (s:=s) w r f) (central f x i.val) := by
  have u := visible (g i).uniform (f,i) l (h.trans (Nat.cast_le.mpr (g i).width))
    (Nat.zero_le k) (Sweep.level f i.val)
  refine u.move (F:=(Prism.place (w+2) f).atSite) (fun a => image_subset_image ?_)
    (position ..)
  exact subset_biUnion_of_mem (line r f (project a f)) (mem_univ i)

theorem sign_of_site (r : Fin n → Row k) (f : Bool) (a : Index n → Fin s)
    {u : Site} (h : u ∈ carried w r f a) :
    if f then 1 ≤ cell u 1 else cell u 1 ≤ 0 := by
  obtain ⟨v,g,rfl⟩ := mem_image.mp h
  obtain ⟨i,_,t⟩ := mem_biUnion.mp g
  rw [line,← Row.footprint,Posts.member] at t
  obtain ⟨_,q,_,b⟩ := t
  obtain ⟨j,_,rfl⟩ := mem_image.mp b
  rw [pointAt,← Frame.coord,cell_site]
  cases f <;> simp [Prism.place,Frame.pos]

theorem separate (w : ℕ) (r t : Fin n → Row k) (a : Index n → Fin s) :
    Disjoint (carried w r false a) (carried w t true a) := by
  apply disjoint_left.mpr
  intro u h g
  have : cell u 1 ≤ 0 := sign_of_site _ _ _ h
  have : 1 ≤ cell u 1 := sign_of_site _ _ _ g
  omega

end

end HP3D.Profile.Runs.Depth
