module

public import HP3D.ReturnRails

/-! Contour path on unequal columns. The endpoint levels differ by at most one. Every positive number of intervening letters is possible. -/
@[expose] public section
namespace HP3D.Profile.Runs.Returns
open Finset Filter Topology
open scoped Classical


namespace Face
open Grid Lower FccHP

variable {s : Set Cell} {x y z : Cell} {n k : ℕ}

theorem flip (h : Wire s x y n k) : Wire s y x n k := by
  obtain ⟨v,t,p,g⟩ := h
  refine ⟨_,t.reverse,?_,?_⟩
  · intro i hi j hj e
    have := p _ (Nat.sub_le ..) _ (Nat.sub_le ..) e
    omega
  rw [steps_back]
  exact g.retrace

theorem tack (h : Wire s y z n k) (i : Step x y) (a : x ∉ s) :
    Wire (insert x s) x z (1+n) (1+k) := by
  have w := (Wire.edge i (step_ne i)).append h (by
    intro u v e
    exact (Set.mem_insert_iff.mp v).resolve_left (fun q => a (q ▸ e)))
  apply w.mono _ le_rfl
  obtain ⟨_,p,_⟩ := h
  have b : y ∈ s := by rw [← p.start]; exact p.inside _ (Nat.zero_le _)
  rintro u ((rfl|rfl)|e)
  · exact .inl rfl
  · exact .inr b
  exact .inr e

theorem climb (x u p z : ℤ) (d : u = x+1 ∨ x = u+1) (n : ℕ) (h : 2 ≤ n) :
    Wire (roof x u p (p+1) z) (pt x p z) (pt u (p+1) z) n 6 := by
  have a : Routes (pt x (p+1) z) (pt u (p+1) z) (roof x u (p+1) (p+1) z) := by
    rcases d with rfl|rfl
    · exact (across_rails ..).1
    rw [roof,Set.union_comm]
    exact (across_rails ..).2
  have t := tack (wiring a (show 0 < n-1 by omega)) (vertical x p z)
    (by simp [roof,top])
  rw [show 1+(n-1)=n by omega] at t
  apply t.mono _ (by decide)
  rintro w (rfl|l|r)
  · exact .inl ⟨rfl,le_rfl,rfl⟩
  · exact .inl ⟨l.1,by have := l.2.1; omega,l.2.2⟩
  exact .inr r

theorem contour (x z p q : ℤ) (d : p-1 ≤ q ∧ q ≤ p+1) (n : ℕ) (h : 2 ≤ n) :
    Wire (roof x (x+1) p q z) (pt x p z) (pt (x+1) q z) n 6 := by
  rcases show q=p ∨ q=p+1 ∨ p=q+1 by omega with rfl|rfl|rfl
  · exact (wiring (across_rails ..).1 (show 0 < n by omega)).mono
      (Set.Subset.refl _) (by decide)
  · exact climb _ _ _ _ (.inl rfl) _ h
  rw [roof,Set.union_comm]
  exact flip (climb _ _ _ _ (.inr rfl) _ h)

end Face

end HP3D.Profile.Runs.Returns
