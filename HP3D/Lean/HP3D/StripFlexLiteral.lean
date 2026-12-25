module

public import HP3D.StripFlexChart

/-! Fold both fixed offsets into the ordinary move decoder and preserve every stream. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles

namespace Detour.Library

namespace Flex
open Train Burst

namespace Packed
open Burst.Lane HP3D.Wide

namespace Fast

/-- The raw fee is biased by 32768. Combine it directly with the two offsets. -/
def literal (k n v u : ℕ) : Lane.Bid :=
  let r := (u >>> 9)%65536
  ⟨(r + 753664 - 1200*n) <<< (21*(350*n+k)),v + fill 20 350 (r+230576)⟩

theorem index {k : ℕ} (e : k<350) : col (sideOf k) (rowOf k) = k := by
  simp only [col,sideOf,rowOf,decide_eq_true_eq]
  split <;> omega

theorem literal_eq {k : ℕ} (e : k<350) (n v u : ℕ) :
    literal k n v u = offer (sideOf k) (rowOf k) n v (Lane.fee u) 0 := by
  simp only [literal,offer,Lane.point,Lane.slot,index e,Lane.fee,Lane.reward,Lane.supplement]
  generalize (u >>> 9) % 65536 = r
  rw [show r+753664-1200*n = ((r:ℤ)-32768 + 786432 - 1200*n).toNat by omega,
      show r+230576 = ((r:ℤ)-32768 + 200*0 - -1200 + 262144).toNat by omega]

def usual (h : Tape) (x : Bool) (u : ℕ) : Option Lane.Bid :=
  let k := Lane.key u
  let s := chart k
  if s.recognize h then some (literal k s.n (s.get x) u) else none

theorem usual_eq (h : Tape) (x : Bool) (u : ℕ) (e : Lane.key u<350) :
    usual h x u = basic h x u := by
  obtain ⟨s,m,a,_⟩ := Data.verified.read e x
  have hn := Data.book.row m
  simp only [Burst.Shape.checked,decide_eq_true_eq] at hn
  have n : (Data.chart (Lane.key u)).n < 28 := by omega
  simp only [usual,basic,read e,decide_eq_true e,Bool.true_and,literal_eq e,sale]
  simp [n]

def one (h : Tape) (x : Bool) (u : ℕ) :=
  if Lane.key u < 350 then usual h x u else decode h x u

theorem one_eq (h : Tape) (x : Bool) (u : ℕ) : one h x u = decode h x u := by
  rw [one]
  split
  · rename_i v
    rw [usual_eq h x u v]
    simp only [decode,ite_eq_left v]
  rfl

def stream (h : Tape) (x : Bool) : ℕ → ℕ → Option Lane.Bid
  | 0, _ => some Lane.Bid.empty
  | n+1, u =>
    match one h x u with
    | none => none
    | some b => (stream h x n (u >>> bits u)).map (Lane.Bid.add b)

theorem stream_eq (h : Tape) (x : Bool) (n u : ℕ) :
    stream h x n u = Packed.stream h x n u := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    simp only [stream,Packed.stream,one_eq,ih]
    rfl

end Fast

end Packed

end Flex

end Detour.Library
end HP3D.Profile.Runs.Strip
