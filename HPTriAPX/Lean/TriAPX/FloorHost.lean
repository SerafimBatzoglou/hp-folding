module
public import TriAPX.FloorRun

/-! Manufacture the protected floor from the clock of the final
two groups. All contacts are allowed anywhere in their marker blocks. -/
@[expose] public section
namespace TriAPX.Patch.Anchors.Insert.Run
open Slots Finset
variable {k n : ℕ} {S : GuardScale k} {A : Anchors S} {I : A.Insert}
    {M T q : ℤ} (R : I.Run n M T q)
    {α : Type} [Fintype α] {B : Triples α} (V : I.Located B)

theorem cut_le : R.cut ≤ I.data.s := by
  have u := (R.G.endpoints false).1
  have t := R.times false _ u
  have z := (R.G.window false u).1
  have := I.data.stop ⟨false,⟨_,mem_range.mp (R.G.sub false u)⟩⟩
  simp only [Bool.false_eq_true,ite_false] at t
  omega

theorem extent {f : Bool} {i : ℕ} (h : i ∈ R.G.indices f) {j : Idx B.word}
    (m : j ∈ block B.word ((V.wall f).copy i)) :
    (R.cut : ℤ) + (if f then R.G.cross M T q else 0) < (V.zero : ℤ)-j.val ∧
      (V.zero : ℤ)-j.val < (R.cut : ℤ) + (if f then R.G.cross M T q else 0) + R.G.duration f := by
  have u := V.read (mem_range.mp (R.G.sub f h)) m
  have := R.times f i h
  have g := R.G.window f h
  unfold width at g
  omega

theorem after {f : Bool} {i : ℕ} (h : i ∈ R.G.indices f) {j : Idx B.word}
    (m : j ∈ block B.word ((V.wall f).copy i)) : j.val < V.zero - R.cut := by
  have := (R.extent V h m).1
  have := (R.G.positive R.space R.big R.rows).2
  have := R.G.short false R.space
  split_ifs at * <;> omega

theorem travel {i j : ℕ} (r : i ∈ R.G.indices true) (l : j ∈ R.G.indices false)
    {a b : Idx B.word} (u : a ∈ block B.word ((V.wall true).copy i))
    (v : b ∈ block B.word ((V.wall false).copy j)) :
    a.val < b.val ∧ |(a.val : ℤ)-b.val| ≤ A.x true i - A.x false j + 2*M + (22+q)*T := by
  have t := R.extent V r u
  have s := R.extent V l v
  simp only [ite_true,Bool.false_eq_true,ite_false] at t s
  have := R.G.cost (M := M) (q := q) R.space r l
  have := (R.G.positive R.space R.big R.rows).2
  rw [abs_eq_max_neg]
  omega

def floor : Floor (V.wall true) (V.wall false) n M T q where
  right := R.G.indices true
  left := R.G.indices false
  front := rfl
  rear := rfl
  rsub := R.G.sub true
  lsub := R.G.sub false
  rsize := (R.G.count true).ge
  lsize := (R.G.count false).ge
  cost i r j l a u b v := by
    have h := (R.travel V r l u v).2
    have := R.G.short false R.space
    change _ ≤ A.x true i - A.x false j + floorAllowance M T q
    unfold floorAllowance
    rw [show (40+q)*T = (22+q)*T+18*T by ring]
    omega
  start := V.zero - R.cut
  afterR _ h _ m := R.after V h m
  afterL _ h _ m := R.after V h m

end TriAPX.Patch.Anchors.Insert.Run
