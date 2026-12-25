module

public import HP3D.StripBitExact

/-! Pay an arbitrary cross row from two independent accounts. For each direction, a fixed bit mask chooses contacts charged at the destination. All others are charged at the source against the union of possible destinations. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


namespace Detour

theorem split_bound (a b s d U R : ℕ) (h : included b U) :
    countBits 48 (overlap a (b <<< s) d) ≤
      countBits 48 (overlap a ((U ^^^ R) <<< s) d) + countBits 48 (b &&& R) := by
  let l := overlap a ((U ^^^ R) <<< s) d
  let r := b &&& R
  let old := overlap a (b <<< s) d
  let move := fun j : ℕ => s+j-d
  have g : support old ⊆ support l ∪ (support r).image move := by
    intro i e
    rw [in_support,show old = overlap a (b <<< s) d from rfl,overlap,Nat.testBit_and,Bool.and_eq_true,
      Nat.testBit_shiftRight,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at e
    obtain ⟨u,q,v⟩ := e
    apply mem_union.mpr
    by_cases t : R.testBit (d+i-s)
    · right
      refine mem_image.mpr ⟨d+i-s,in_support.mpr ?_,?_⟩
      · simp [r,Nat.testBit_and,v,t]
      unfold move; omega
    left
    apply in_support.mpr
    simp [l,overlap,Nat.testBit_and,u,Nat.testBit_shiftRight,Nat.testBit_shiftLeft,
      q,Nat.testBit_xor,t,included_bits h v]
  have c := (card_le_card g).trans (card_union_le ..)
  have k := card_image_le (f:=move) (s:=support r)
  have w := count_bound 48 old
  have y := (pop_limit 48 old).1
  have x := (pop_limit 48 l).2
  have z := (pop_limit 48 r).2
  change countBits 48 old ≤ countBits 48 l + countBits 48 r
  omega

def send (U : ℕ) (R : ℕ → ℕ) (p : Panel) :=
  (offsets.map fun d => countBits 48 (overlap p.E ((U ^^^ R d) <<< (429*p.n)) d)).sum

def receive (R : ℕ → ℕ) (p : Panel) :=
  (offsets.map fun d => countBits 48 (p.E &&& R d)).sum

theorem split_contact {U : ℕ} (R : ℕ → ℕ) (p q : Panel) (h : included q.E U) :
    p.across q ≤ send U R p + receive R q := by
  unfold Panel.across forward send receive
  generalize offsets = ds
  induction ds with
  | nil => simp
  | cons d l ih =>
    simp only [List.map_cons,List.sum_cons]
    have := split_bound p.E q.E (429*p.n) d U (R d) h
    omega

theorem more_contact {a b c e : ℕ} (p : included a b) (q : included c e) :
    forward a c ≤ forward b e := by
  unfold forward
  generalize offsets = ds
  induction ds with
  | nil => simp
  | cons d l ih =>
    simp only [List.map_cons,List.sum_cons]
    refine Nat.add_le_add (count_mono _ ?_) ih
    intro i h
    simp only [overlap,Nat.testBit_and,Nat.testBit_shiftRight,Bool.and_eq_true] at h ⊢
    exact ⟨⟨included_bits p h.1.1,h.1.2⟩,included_bits q h.2⟩

end Detour

end HP3D.Profile.Runs.Strip
