module

public import HP3D.DepthTower

/-! Concatenate neighboring sequences of posts at their outer ends. Across a join the next top may stay level or drop by one. -/
@[expose] public section
namespace HP3D.Profile.Runs.Depth
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


def band (x z : ℤ) (n : ℕ) (l h : ℕ → ℕ) : Set Cell := {p | p 2=z ∧
  ∃ i < n, p 0=x+i ∧ (l i:ℤ) ≤ p 1 ∧ p 1 < h i}

def Traversal (x z : ℤ) (n : ℕ) (l h : ℕ → ℕ) :=
  Filled (band x z n l h) (pt x (h 0-1:ℤ) z) (pt (x+n-1) (h (n-1)-1:ℤ) z)
    (∑ i ∈ range n, (h i-l i))

variable {n s : ℕ} {l h : ℕ → ℕ} {x z : ℤ}

theorem band_append (x z : ℤ) (n s : ℕ) (l h : ℕ → ℕ) :
    band x z (n+s) l h = band x z n l h ∪
      band (x+n) z s (fun i => l (n+i)) (fun i => h (n+i)) := by
  ext p
  simp only [band,Set.mem_union,Set.mem_ofPred_eq]
  constructor
  · rintro ⟨g,i,u,w,y⟩
    by_cases a : i<n
    · exact .inl ⟨g,i,a,w,y⟩
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : n ≤ i)
    exact .inr ⟨g,j,by omega,by omega,y⟩
  rintro (⟨g,i,u,w,y⟩|⟨g,i,u,w,y⟩)
  · exact ⟨g,i,by omega,w,y⟩
  exact ⟨g,n+i,by omega,by omega,y⟩

theorem across_top {a b : ℕ} (j : b ≤ a) (e : a ≤ b+1) (t z : ℤ) :
    Step (pt t (a-1:ℤ) z) (pt (t+1) (b-1:ℤ) z) := by
  rcases show (b:ℤ)-1=a-1 ∨ (b:ℤ)-1=a-1-1 by omega with u|u
  · rw [u]
    exact Returns.Face.across ..
  rw [u]
  simp [step_delta]
  decide

theorem Traversal.concat (p : Traversal x z n l h)
    (q : Traversal (x+n) z s (fun i => l (n+i)) (fun i => h (n+i))) (a : 0<s)
    (j : h n ≤ h (n-1)) (e : h (n-1) ≤ h n + 1) :
    Traversal x z (n+s) l h := by
  have u := across_top j e (x+n-1) z
  rw [sub_add_cancel] at u
  unfold Traversal at *
  simp only [Nat.add_zero] at q
  have r := p.concat q u (by
    apply Set.disjoint_left.mpr
    rintro t ⟨_,i,g,w,_⟩ ⟨_,i',_,w',_⟩
    omega)
  rw [band_append x z n s l h,sum_range_add,Nat.cast_add,← add_assoc,
    show n+s-1=n+(s-1) by omega]
  exact r

theorem band_one (x z : ℤ) (l h : ℕ → ℕ) :
    band x z 1 l h = post x z (l 0) (h 0-l 0) := by
  ext p
  simp [band,post]
  omega

end HP3D.Profile.Runs.Depth
