module

public import SquareFold.LaneSignals

/-! A family of spacing trees evaluated without trusting the proposed
pivots. A zero first pivot requires a path with no extra hypotheses. -/
@[expose] public section
namespace SquareFold.Lane

structure Paths where
  moves : ℕ
  left : ℕ
  right : ℕ

structure Choices where
  short : ℕ
  long : ℕ
  second : ℕ
  one : Paths
  two : Paths
  three : Paths

def Paths.trial (q : Paths) (n d t k c s l : ℕ) :=
  test n d t k c s l q.moves q.left q.right

def Choices.trial (q : Choices) (n d t k c : ℕ) :=
  let s := q.short
  let l := q.long
  let y := q.second
  if fits n 6 k && fits n 64 c && fits n 64 s && fits n 64 l && fits n 64 y then
    let sz := nonzero n s ^^^ ones n
    let lz := nonzero n l ^^^ ones n
    let yz := nonzero n y ^^^ ones n
    below n k c &&& pivot n k s &&& pivot n k l &&& pivot n k y &&&
      (sz ||| lz) &&& q.one.trial n d t k c s l &&&
      ((sz &&& lz) ||| (q.two.trial n d t k c (l ||| y) s &&&
        (yz ||| q.three.trial n d t k c l (s ||| y))))
  else 0

variable {n d t k c s l i : ℕ}

theorem Paths.proves {q : Paths} (hd : d ≤ 128) (ht : 2 ≤ t) (hT : t ≤ T) (hi : i < n)
    (mc : read c i < 2^(read k i)) (ms : read s i < 2^(read k i)) (ml : read l i < 2^(read k i))
    (ok : on (q.trial n d t k c s l) i) :
    PathFor t (read k i) (read c i) (read s i) (read l i) :=
  test_ok hd ht hT hi mc ms ml rfl (test_bit hd hT hi ok)

theorem Choices.proves {q : Choices} (hd : d ≤ 128) (ht : 2 ≤ t) (hT : t ≤ T) (hi : i < n)
    (ok : on (q.trial n d t k c) i) : Covered t (read k i) (read c i) := by
  simp only [trial] at ok
  split at ok
  · rename_i h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨hk,hc⟩,hs⟩,hl⟩,hy⟩ := h
    simp only [on_and,on_or,invert hi,nonzero_iff hs hi,nonzero_iff hl hi,nonzero_iff hy hi,
      not_not] at ok
    obtain ⟨⟨⟨⟨⟨⟨co,ps⟩,pl⟩,py⟩,one⟩,w₁⟩,rest⟩ := ok
    have mc := (below_iff hk hc hi).mp co
    obtain ⟨ms,a⟩ := pivot_ok hk hs hi ps
    obtain ⟨ml,b⟩ := pivot_ok hk hl hi pl
    obtain ⟨my,z⟩ := pivot_ok hk hy hi py
    apply cases_three a b z one (Paths.proves hd ht hT hi mc ms ml w₁)
    intro nontrivial
    obtain ⟨w₂,other⟩ := rest.resolve_left (by tauto)
    constructor
    · rw [← read_or]
      exact Paths.proves hd ht hT hi mc (by rw [read_or]; exact Nat.or_lt_two_pow ml my) ms w₂
    intro pos
    rw [← read_or]
    exact Paths.proves hd ht hT hi mc ml (by rw [read_or]; exact Nat.or_lt_two_pow ms my)
      (other.resolve_left pos)
  exact False.elim (off_zero ok)

end SquareFold.Lane
