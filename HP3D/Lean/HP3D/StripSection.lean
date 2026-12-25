module

public import HP3D.StripBay

/-! A paid strip section with a shared donor set. Account for claimed moves at their actual levels before inverting the second side. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


noncomputable section

def donors (z : ℤ) (n : ℕ) (A : Finset Site) := A ∪ pad z n

structure Section (a : Gaps) (x y z : ℤ) (n : ℕ) (A : Finset Site)
    (k r : ℕ) : Prop where
  pos : 0 < n
  openEnds : spare x y z n
  extra : Extra z n A
  pay : ∃ u, r ≤ mass z n A + 2*u ∧
    Built a (bay x y z n) (pt x 0 z) (pt y 0 (z+n-1)) k (retained z n A) (donors z n A) u

def Joint (w : Gaps) (i j z : ℤ) (A B : Finset Site) (r : ℕ) :=
  Bend.allowed i j ∧ ∃ u, r ≤ 2*(links A B + u) ∧
    Built w (joinZone i j z) (pt i 0 (z-1)) (pt j 0 z) 134 ∅ (donors (z-1) 2 (A∪B)) u

variable {a b w : Gaps} {x i j y z : ℤ} {n m k l r t u : ℕ} {A B C D : Finset Site}

theorem donors_grow {w : ℤ} (h : w ≤ z) (g : z+n ≤ w+m) (a : A ⊆ B) :
    donors z n A ⊆ donors w m B := union_subset_union a (pad_grows h g)

theorem Joint.mono (e : Joint w i j z A B r) (h : A ⊆ C) (g : B ⊆ D) (p : t ≤ r) :
    Joint w i j z C D t := by
  obtain ⟨a,u,c,v⟩ := e
  have := links_mono h g
  exact ⟨a,u,by omega,v.mono (Set.Subset.refl _) le_rfl (Subset.refl _)
    (donors_grow le_rfl le_rfl (union_subset_union h g)) le_rfl⟩

theorem retained_add (z : ℤ) (n m : ℕ) (A B : Finset Site) :
    retained z n A ∪ retained (z+n) m B = retained z (n+m) (A∪B) := by
  rw [retained,retained,retained,spine_add]
  ext v
  simp only [mem_union]
  tauto

theorem Section.join (p : Section a x i z n A k r) (q : Section b j y (z+n) m B l t)
    (e : Joint w i j (z+n) A B u) :
    Section (a++w++b) x y z (n+m) (A∪B) (k+134+l) (r+u+t) := by
  have h := p.pos
  have g := q.pos
  obtain ⟨d,U,c,f⟩ := e
  obtain ⟨R,a₁,b₁⟩ := p.pay
  obtain ⟨T,a₂,b₂⟩ := q.pay
  have hit := (b₁.append f (boundaryL _ _ _ _ _)).append b₂ (boundaryR _ _ _ _ _ _ _)
  rw [union_empty,retained_add,show z+n+m-1=z+((n+m:ℕ):ℤ)-1 by omega] at hit
  refine ⟨by omega,spare_long _ _ _ (by omega),p.extra.add q.extra,R+U+T,?_,?_⟩
  · have := p.extra.combine q.extra
    omega
  apply hit.mono (combined d h g p.openEnds q.openEnds) le_rfl (Subset.refl _) _ le_rfl
  exact union_subset (union_subset (donors_grow le_rfl (by omega) subset_union_left)
    (donors_grow (by omega) (by omega) (Subset.refl _)))
    (donors_grow (by omega) (by omega) subset_union_right)

end

end HP3D.Profile.Runs.Strip
