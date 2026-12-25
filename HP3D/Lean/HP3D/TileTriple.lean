module

public import HP3D.TilePosts

/-! A uniform traversal for triples of arbitrary depths. Weave up the last two posts, ending on the third. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

theorem weave (x z y : ℤ) {m n : ℕ} (a : 0 < m) (b : 0 < n) (d : m ≤ n+1) :
    Filled (post x z y m ∪ post (x+1) z y n)
      (pt x y z) (pt (x+1) (y+n-1) z) (m+n) := by
  induction m generalizing y n with
  | zero => omega
  | succ m ih =>
    by_cases e : m=0
    · subst m
      simpa only [Nat.zero_add,Nat.cast_one,add_sub_cancel_right] using
        pair x z y y a b (.inl rfl)
    by_cases f : n=1
    · subst n
      have u : m=1 := by omega
      subst m
      exact (up x z y a).concat (up (x+1) z y b)
        (by simp [step_delta]; rw [show y-(y+2-1) = -1 by omega]; decide) (apart (by omega))
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero b.ne'
    have g := ih (y+1) (by omega) (n:=t) (by omega) (by omega)
    have l := pair x z y y (show 0 < 1 by decide) (show 0 < 1 by decide) (.inl rfl)
    simp only [Nat.cast_one,add_sub_cancel_right] at l
    have h := l.concat g (by simp [step_delta]; decide) (by
      apply Set.disjoint_left.mpr
      simp only [post,Set.mem_union,Set.mem_ofPred]
      intros
      omega)
    have eq : (post x z y 1 ∪ post (x+1) z y 1) ∪
          (post x z (y+1) m ∪ post (x+1) z (y+1) t) =
        (post x z y (m+1) ∪ post (x+1) z y (t+1)) := by
      ext p
      simp only [post,Set.mem_union,Set.mem_ofPred]
      omega
    rwa [eq,show 1+1+(m+t)=m+1+(t+1) by omega,
      show y+1+t-1=y+((t+1:ℕ):ℤ)-1 by omega] at h

theorem triple (x z y : ℤ) {l m n : ℕ} (a : 0 < l) (b : 0 < m) (c : 0 < n)
    (d : m ≤ n+1) :
    Filled (post x z y l ∪ (post (x+1) z y m ∪ post (x+2) z y n))
      (pt x (y+l-1) z) (pt (x+2) (y+n-1) z) (l+m+n) := by
  have p := weave (x+1) z y b c d
  rw [show x+1+1=x+2 by omega] at p
  rw [Nat.add_assoc]
  exact (up x z y a).reverse.concat p (Returns.Face.across ..)
    (Disjoint.union_right (apart (by omega)) (apart (by omega)))

end Tiles

end HP3D.Profile.Runs
