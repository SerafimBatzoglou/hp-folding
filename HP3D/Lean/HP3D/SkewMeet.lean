module

public import HP3D.SkewCap

/-! Capping both tilted faces and crossing the actual middle gap yields an extremal placed path with all designated sites. -/
@[expose] public section
namespace HP3D.Profile.Runs.Skew
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


open Tiles.Pads

variable {n s W w : ℕ} {f : Bool} {F G : Fin n → List Bool} {a : Fin n → Fin s}
  {p δ : ℝ} {i : Fin n} {u : Site}
variable {B P : ℕ}

variable {x y u : Gaps}

theorem Through.close (h : Through F f w B a x) (c : n ≤ B) (l : w ≤ B)
    (d : 1 ≤ B) (e : y.length=8*B) :
    ∃ k, k ≤ 6*(n*B)+23*n+4 ∧ Half (radius w n) f (x++y) k (retained F w f a) := by
  obtain ⟨i,j,g,t,v,k,L,R,rfl,z,h,b,q,r,t',o⟩ := h
  rw [List.append_assoc (g++t) v]
  refine ⟨9+k+4,by omega,?_⟩
  apply cap o (rooms_bound ..) (r.initial z) t'.1 (free t')
  · have := r.2.2.2
    have := Sweep.span_le g
    omega
  have g := Sweep.span_le (v++y)
  rw [List.length_append] at g
  unfold radius
  omega

theorem meet {j k : ℕ} {A C : Finset Site}
    (p : Half n true x j A) (q : Half n false y k C) (m : ℕ) :
    ∃ S a b, Lower.Placed (x.reverse++[m]++y) S a b (j+3+k) (C∪A) ∧
      (∀ d ∈ S, a 2 ≤ d 2 ∧ d 2 ≤ b 2) := by
  obtain ⟨g,a,l,e,r⟩ := p
  obtain ⟨h,b,t,d,i⟩ := q
  have z := r.reverse.join (polar m A) (fun _ a b => a.2.2 b)
  have c := z.append i (by
    rintro w (a|a) b
    · have j : 1 ≤ w 1 := a.1
      have k : w 1 ≤ 0 := b.1
      omega
    exact b.2.2 a)
  rw [union_empty] at c
  obtain ⟨_,u,_⟩ := c
  refine ⟨_,_,_,u.mono (Set.Subset.refl _) le_rfl
    (by rw [union_comm C A]; exact subset_union_left),?_⟩
  rintro p ((r|r)|r) <;> simp only [zone,Set.mem_ofPred_eq,Pads.seam,Prism.sign,
    Bool.false_eq_true,ite_true,ite_false] at r l e t d <;> omega

end HP3D.Profile.Runs.Skew
