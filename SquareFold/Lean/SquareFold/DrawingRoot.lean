module

public import SquareFold.DrawingSeed
public import SquareFold.ReplayFeed

/-! Match the opening digit of an actual replay to the drawing.
R is the remaining distance between the two current anchors. -/
@[expose] public section
namespace SquareFold.Drawing.Opening
open SquareHP Rung
open Rung.Layer (point)

def arcLength (a : ℤ) (digit : ℕ) := if digit = 0 then a else a+2

def Ready (digit : ℕ) (a R : ℤ) (M : ℤ → Prop) (k : ℕ) :=
  M 0 ∧ M R ∧
  if digit = 0 then Bonus a (R+1) (R+a-1) M k
  else if digit = 1 ∨ digit = 7 then M (R+a) ∧ Bonus a (R+1) (R+a-1) M k
  else M (R+2) ∧ Bonus a (R+3) (R+a+1) M k

def loss (i : ℤ) : ℤ := if i = 1 then 2 else 0

variable {a R : ℤ} {digit k : ℕ} {M : ℤ → Prop} {r : Replay.Record} {b : Replay.Feed}

theorem selection (use : Replay.seed 3 Replay.start b digit = some r) :
    (digit = 0 ∧ r.face = 3 ∧ r.value + b.price = 2) ∨
    ((digit = 1 ∨ digit = 7 ∨ digit = 2 ∨ digit = 6) ∧ r.face = digit ∧
      r.value + b.price = 4) := by
  simp only [Replay.seed,↓reduceIte] at use
  split_ifs at use <;> simp only [Option.some.injEq] at use
  all_goals subst r; dsimp only; omega

theorem drawn (use : Replay.seed 3 Replay.start b digit = some r)
    (ha : 0 < a) (oa : a%2=1) (hr : 0 < R) (marks : Ready digit a R M k) :
    ∃ (o : Opening r.face (arcLength a digit)) (j : ℕ), o.Pays R M j ∧
      r.value + b.price + 2*k - loss a - loss R ≤ 2*j := by
  obtain ⟨x,y,q⟩ := marks
  rcases selection use with ⟨rfl,e,h⟩|⟨s,e,h⟩
  · rw [e]
    refine ⟨single ha oa,_,single_pays ha oa hr x y q,?_⟩
    unfold loss point
    split_ifs <;> simp only [zero_mul,one_mul] <;> omega
  have val : r.value + b.price + 2*k - loss a - loss R ≤
      2*((point a + point R + k:ℕ):ℤ) := by
    unfold loss point
    split_ifs <;> omega
  rw [e]
  rcases s with rfl|rfl|rfl|rfl <;> simp only [arcLength,OfNat.ofNat_ne_zero,↓reduceIte] at *
  · exact ⟨_,_,(sideways ha oa).payLeft (by unfold valid; decide) ha hr q.1 y x q.2,val⟩
  · exact ⟨_,_,(vertical ha oa).payLeft (by unfold valid; decide) ha hr q.1 y x q.2,val⟩
  · exact ⟨_,_,(sideways ha oa).payRight ha hr x q.1 y q.2,val⟩
  exact ⟨_,_,(vertical ha oa).payRight ha hr x q.1 y q.2,val⟩

theorem seed_fold {w : Word} {s : ℤ} {l : ℕ} (t : Finset (Idx w))
    (use : Replay.seed 3 Replay.start b digit = some r)
    (ha : 0 < a) (oa : a%2=1) (hr : 0 < R)
    (len : (w.length:ℤ) ≤ R+arcLength a digit) (lo : 0 ≤ s) (hi : s < R+arcLength a digit)
    (marks : Ready digit a R (Present t (R+arcLength a digit) s) k)
    (inner : Stack r.face R (Present t (R+arcLength a digit) s) l) :
    ∃ f : Fold w, r.value + b.price + 2*k - loss a - loss R + 2*l ≤ 2*(paid f t:ℤ) := by
  obtain ⟨o,j,pay,c⟩ := drawn use ha oa hr marks
  have ok : 0 < arcLength a digit := by unfold arcLength; split <;> omega
  have := inner.collect t o ok hr len lo hi pay
  exact ⟨_,show _ ≤ 2*(paid ((o.loop inner.compile ok hr).restrict w len lo hi) t:ℤ) by omega⟩

end SquareFold.Drawing.Opening
