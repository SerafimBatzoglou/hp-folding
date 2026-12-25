module

public import SquareFold.CutCaps

/-! A stack with a height maximum and a scored fold in the common
comparison class. -/
@[expose] public section
namespace SquareFold
open SquareHP Sweep

abbrev Slim (w : Word) := { f : Fold w // Thin f.pos 12 }

namespace Drawing

structure Summit (f : ℕ) (R : ℤ) (M : ℤ → Prop) (k : ℕ) where
  stack : Stack f R M k
  shape : Peak stack.compile.path R

namespace Summit
variable {f g k l : ℕ} {d e R : ℤ} {M : ℤ → Prop}

def stop (hr : 0 < R) (odd : R%2=1) : Summit f R M 0 :=
  ⟨.stop hr odd,peak_close f hr odd⟩

def move (t : Tile f g d e) (rise : Climb t) (room : d+e < R) (ok : t.Pays R M k)
    (tail : Summit g (R-d-e) (fun i => M (d+i)) l) : Summit f R M (k+l) :=
  ⟨.move t room ok tail.stack,rise.wrap tail.shape⟩

def forget (bits : f=g ∨ (f<4 ∧ f &&& g = g)) (budget : k ≤ l)
    (tail : Summit g R M l) : Summit f R M k :=
  ⟨.forget bits budget tail.stack,tail.shape⟩

end Summit
end Drawing
end SquareFold

namespace SquareFold.Drawing.Opening
open SquareHP Rung Sweep
open Rung.Layer (point)

variable {a R : ℤ} {digit k : ℕ} {M : ℤ → Prop} {r : Replay.Record} {b : Replay.Feed}

theorem drawn_narrow (use : Replay.seed 3 Replay.start b digit = some r)
    (ha : 0 < a) (oa : a%2=1) (hr : 0 < R) (marks : Ready digit a R M k) :
    ∃ (o : Opening r.face (arcLength a digit)) (j : ℕ), Narrow o.path (arcLength a digit) 2 ∧ o.Pays R M j ∧
      r.value + b.price + 2*k - loss a - loss R ≤ 2*j := by
  obtain ⟨x,y,q⟩ := marks
  rcases selection use with ⟨rfl,e,h⟩|⟨s,e,h⟩
  · rw [e]
    refine ⟨single ha oa,_,single_open ha oa,single_pays ha oa hr x y q,?_⟩
    unfold loss point
    split_ifs <;> simp only [zero_mul,one_mul] <;> omega
  have val : r.value + b.price + 2*k - loss a - loss R ≤
      2*((point a + point R + k:ℕ):ℤ) := by
    unfold loss point
    split_ifs <;> omega
  rw [e]
  rcases s with rfl|rfl|rfl|rfl <;> simp only [arcLength,OfNat.ofNat_ne_zero,↓reduceIte] at *
  · exact ⟨_,_,flip_open (sideways_open ha oa),(sideways ha oa).payLeft (by unfold valid; decide) ha hr q.1 y x q.2,val⟩
  · exact ⟨_,_,flip_open (vertical_open ha oa),(vertical ha oa).payLeft (by unfold valid; decide) ha hr q.1 y x q.2,val⟩
  · exact ⟨_,_,sideways_open ha oa,(sideways ha oa).payRight ha hr x q.1 y q.2,val⟩
  exact ⟨_,_,vertical_open ha oa,(vertical ha oa).payRight ha hr x q.1 y q.2,val⟩

theorem seed_slim {w : Word} {s : ℤ} {l : ℕ} (t : Finset (Idx w))
    (use : Replay.seed 3 Replay.start b digit = some r)
    (ha : 0 < a) (oa : a%2=1) (hr : 0 < R)
    (len : (w.length:ℤ) ≤ R+arcLength a digit) (lo : 0 ≤ s) (hi : s < R+arcLength a digit)
    (marks : Ready digit a R (Present t (R+arcLength a digit) s) k)
    (inner : Summit r.face R (Present t (R+arcLength a digit) s) l) :
    ∃ f : Slim w, r.value + b.price + 2*k - loss a - loss R + 2*l ≤ 2*(paid f t:ℤ) := by
  obtain ⟨o,j,narrow,pay,c⟩ := drawn_narrow use ha oa hr marks
  have ok : 0 < arcLength a digit := by unfold arcLength; split <;> omega
  have := inner.stack.collect t o ok hr len lo hi pay
  let L := o.loop inner.stack.compile ok hr
  have cut : Narrow L.path (R+arcLength a digit) 4 := circuit_bound narrow inner.shape
  have thin : Thin (L.restrict w len lo hi).pos 12 :=
    (Narrow.restrict (c := L) cut w len lo hi).grow (by decide)
  refine ⟨⟨_,thin⟩,?_⟩
  change _ ≤ 2*(paid ((o.loop inner.stack.compile ok hr).restrict w len lo hi) t:ℤ)
  omega

end SquareFold.Drawing.Opening
