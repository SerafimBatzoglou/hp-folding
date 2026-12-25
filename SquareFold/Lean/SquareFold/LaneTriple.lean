module

public import SquareFold.LaneReach

/-! One projected word per implication. Both shapes consist of two
runs of ones in the low positions, followed by the fixed suffix. -/
@[expose] public section
namespace SquareFold.Lane
open Circle Circle.Orbit
variable {m t n k x j r l i a b d e u v z q : ℕ}

def triple (head offset len whole x : ℕ) :=
  (2^head-1) ||| ((2^len-1) <<< offset) ||| (x <<< whole)

theorem triple_word (h g p f n x : ℕ) :
    word (h+g+(p+f)+n) (triple h (h+g) p (h+g+(p+f)) x) =
    (Projection.ones h ++ Projection.zeros g ++
      (Projection.ones p ++ Projection.zeros f)) ++ word n x := by
  have low (s y : ℕ) : 2^s-1 < 2^(s+y) := by
    have := Nat.two_pow_pos s
    exact lt_of_lt_of_le (by omega : 2^s-1 < 2^s) (Nat.pow_le_pow_right (by decide) (by omega))
  have w : 2^h-1 ||| ((2^p-1) <<< (h+g)) < 2^(h+g+(p+f)) := by
    apply Nat.or_lt_two_pow
    · rw [Nat.add_assoc h]
      exact low _ _
    rw [Nat.add_comm (h+g)]
    exact shifted (low p f) le_rfl
  rw [triple,word_cat w,word_cat (low h g),word_run,word_run]

theorem triple_right (j z i n x : ℕ) :
    word (j+1+z+i+n) (triple (j+1) (j+1+z) i (j+1+z+i) x) =
      true :: ((Projection.ones j ++ Projection.zeros z ++ Projection.ones i) ++ word n x) := by
  simpa [Projection.zeros,Projection.ones,List.replicate_succ] using
    triple_word (j+1) z i 0 n x

theorem triple_left (l z r n x : ℕ) :
    word (l+1+z+r+n) (triple 1 (l+1) z (l+1+z+r) x) =
      true :: ((Projection.zeros l ++ Projection.ones z ++ Projection.zeros r) ++ word n x) := by
  simpa [Nat.add_comm 1 l,← Nat.add_assoc,Projection.zeros,Projection.ones] using
    triple_word 1 l z r n x

theorem reach_triple (hm : 0 < m) (hk : 1 ≤ k) (sz : k ≤ 2*m)
    (ab : a+b+1=k) (bw : b+1+weight (2*m-k) x=m)
    (initial : j=0 → r=a)
    (final : (d=0 ∧ (l=0 ∧ i=b ∨ i=0 ∧ l=a)) ∨
      (d≠0 ∧ 1≤l ∧ 1≤i ∧ l+e=a+1 ∧ i+d=b+1))
    (pos : 0 < z)
    (hit :
      (z+a=r+l ∧ Covered t (j+1+z+i+(2*m-k)) (triple (j+1) (j+1+z) i (j+1+z+i) x)) ∨
      (z+b=i+j ∧ Covered t (l+1+z+r+(2*m-k)) (triple 1 (l+1) z (l+1+z+r) x))) :
    Reach m t (enter k x j r) (leave k x d e) := by
  apply next_mark hm hk sz ab bw initial final
  intro s col gap val eq ha hb f g
  rcases hit with ⟨h,w⟩|⟨h,w⟩
  · have q := sharedZeros ha.symm f g (by omega)
    rw [show r+l-a=z by omega] at q
    apply w.sublist val (by omega)
    change (word _ _).Sublist _
    rw [triple_right,eq]
    exact (q.append_right _).cons_cons true
  have q := sharedOnes hb.symm f g (by omega)
  rw [show i+j-b=z by omega] at q
  apply w.sublist val (by omega)
  change (word _ _).Sublist _
  rw [triple_left,eq]
  exact (q.append_right _).cons_cons true

end SquareFold.Lane
