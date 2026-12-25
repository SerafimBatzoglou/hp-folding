module

public import HP3D.TileTriple

/-! Arbitrary width, full interior posts and separately chosen end depths. Peel pairs until only one pair or triple remains. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

def bar (x z : ℤ) (n l k r : ℕ) : Set Cell := {p |
  p 2=z ∧ x ≤ p 0 ∧ p 0 < x+n ∧ 0 ≤ p 1 ∧
    (p 0=x → p 1<l) ∧ (p 0=x+n-1 → p 1<r) ∧
    (x < p 0 → p 0 < x+n-1 → p 1<k)}

theorem peel (x z : ℤ) {n : ℕ} (e : 2 ≤ n) (l k r : ℕ) :
    bar x z (n+2) l k r =
      (post x z 0 l ∪ post (x+1) z 0 k) ∪ bar (x+2) z n k k r := by
  ext p
  simp only [bar,post,Set.mem_ofPred,Set.mem_union]
  omega

theorem bar_fill (x z : ℤ) {n : ℕ} (e : 2 ≤ n) {l k r : ℕ}
    (a : 0 < l) (b : 0 < k) (c : 0 < r) (d : k ≤ r+1) :
    Filled (bar x z n l k r) (pt x (l-1:ℤ) z) (pt (x+n-1) (r-1:ℤ) z)
      (l+(n-2)*k+r) := by
  induction n using Nat.strong_induction_on generalizing l x with
  | ind n ih =>
    by_cases t : n=2
    · subst n
      rw [show bar x z 2 l k r = post x z 0 l ∪ post (x+1) z 0 r by
        ext p; simp only [bar,post,Set.mem_ofPred,Set.mem_union]; omega,
        show x+((2:ℕ):ℤ)-1=x+1 by omega]
      simpa using pair x z 0 0 a c (.inl rfl)
    by_cases t : n=3
    · subst n
      rw [show bar x z 3 l k r =
          post x z 0 l ∪ (post (x+1) z 0 k ∪ post (x+2) z 0 r) by
        ext p; simp only [bar,post,Set.mem_ofPred,Set.mem_union]; omega,
        show x+((3:ℕ):ℤ)-1=x+2 by omega]
      simpa using triple x z 0 a b c d
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le e
    rw [Nat.add_comm 2,peel _ _ (by omega)]
    have u := ih m (by omega) (x+2) (by omega) b
    have g := pair x z 0 0 a b (.inl rfl)
    simp only [zero_add] at g
    have h := g.concat u (by simpa only [show x+1+1=x+2 by omega] using Returns.Face.across (x+1) (k-1:ℤ) z)
      (by
        apply Set.disjoint_left.mpr
        rintro p (f|f) w <;> have := f.1 <;> have := w.2.1 <;> omega)
    have y : (m-2)*k + 2*k = m*k := by rw [← add_mul,show m-2+2=m by omega]
    rw [show x+2+m-1=x+((m+2:ℕ):ℤ)-1 by omega] at h
    rwa [Nat.add_sub_cancel,show l+m*k+r=l+k+(k+(m-2)*k+r) by omega]

end Tiles

end HP3D.Profile.Runs
