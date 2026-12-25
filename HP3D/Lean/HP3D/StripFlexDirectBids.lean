module

public import HP3D.StripFlexDirectInputs

/-! Primitive tests for fees, suffixes and bid streams agree with the existing checks. -/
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

namespace Direct
open Fast

def mx (x y : ℕ) : ℕ :=
  let z := Nat.land (Nat.sub (Nat.add (markedBits 20 9800) x) y) (markedBits 20 9800)
  Nat.xor y (Nat.land (Nat.xor y x) (Nat.sub z (Nat.shiftRight z 20)))

def clear (v : ℕ) := Nat.beq (Nat.land v (markedBits 20 9800)) 0
def clean (v : ℕ) := Nat.ble (Nat.add v 1) (Lane.limit 20 9800) && clear v
def enough (x y : ℕ) :=
  Nat.beq (Nat.land (Nat.sub (Nat.add (markedBits 20 350) x) (Nat.mod y (Lane.limit 20 350))) (markedBits 20 350)) (markedBits 20 350)
def grow (d v : ℕ) := Nat.add v (Nat.mul d (Lane.units 20 9800))
def adjust (d e u v : ℕ) : Option ℕ :=
  bif Nat.beq d e then
    let w := grow d (mx u v)
    bif clear w then some w else none
  else
    let i := grow d u
    let j := grow e v
    bif clear i && clear j then some (mx i j) else none

noncomputable def out (m : List Lane.Node) (c : ℕ) : Bool :=
  match page m (Nat.mod c 65536) with
  | none => false
  | some i => clean (brief c).value && carries (brief c) i

def joinBid (a b : Lane.Bid) : Lane.Bid :=
  let y := b.pay
  let x := a.pay
  let z := Nat.land (Nat.sub (Nat.add (markedBits 20 350) x) y) (markedBits 20 350)
  ⟨Nat.lor a.seed b.seed,Nat.xor y (Nat.land (Nat.xor y x) (Nat.sub z (Nat.shiftRight z 20)))⟩

def usualBid (h : Tape) (x : Bool) (u : ℕ) : Option Lane.Bid :=
  let k := Nat.mod u 512
  bif Nat.ble k 349 then
    let s := chart k
    let v := Nat.mod h.v (Nat.pow 2 s.n)
    bif Nat.ble s.n h.n && Nat.beq (Nat.mod v (Nat.pow 2 s.shift)) 0 && s.bits.testBit (Nat.div v (Nat.pow 2 s.shift)) then
      let r := Nat.mod (Nat.shiftRight u 9) 65536
      some ⟨Nat.shiftLeft (Nat.sub (Nat.add r 753664) (Nat.mul 1200 s.n)) (Nat.mul 21 (Nat.add (Nat.mul 350 s.n) k)),
        Nat.add (s.get x) (Nat.mul (Nat.add r 230576) (Lane.units 20 350))⟩
    else none
  else Packed.decode h x u

noncomputable def runBids (h : Tape) (x : Bool) (n : ℕ) : ℕ → Option Lane.Bid :=
  Nat.rec (motive:=fun _ => ℕ → Option Lane.Bid) (fun _ => some Lane.Bid.empty)
    (fun _ ih u => match usualBid h x u with
    | none => none
    | some b => (ih (Nat.shiftRight u (bits u))).map (joinBid b)) n

def following (p : Lane.Frame) (d : Bool) (j : Lane.Frame) : Bool :=
  (j.x == p.y) && (j.y == p.z) && (j.z == p.a) && (j.a == d) &&
  Nat.ble j.h.n (Nat.add p.h.n 1) && Nat.beq (Nat.mod (Nat.add (Nat.mul (Nat.mod p.h.v (Nat.pow 2 p.h.n)) 2)
  (bitOf p.x)) (Nat.pow 2 j.h.n)) j.h.v


theorem clear_eq (v : ℕ) : clear v = Lane.clean 20 9800 v := rfl
theorem clean_eq (v : ℕ) : clean v = Lane.check 20 9800 v := rfl

theorem adjust_eq (d e u v : ℕ) : adjust d e u v = alignFees d e u v := by
  simp only [adjust,alignFees,Bool.cond_eq_ite,Nat.beq_eq,clear_eq]
  rfl

theorem out_eq : out = Pages.output := by
  funext m c
  simp only [out,Pages.output,page_eq,brief_eq,clean_eq]
  rfl

theorem usualBid_eq (h : Tape) (x : Bool) (u : ℕ) : usualBid h x u = Fast.one h x u := by
  have eq (s : Sheet) : (Nat.ble s.n h.n &&
      Nat.beq (Nat.mod (Nat.mod h.v (Nat.pow 2 s.n)) (Nat.pow 2 s.shift)) 0 &&
      s.bits.testBit (Nat.div (Nat.mod h.v (Nat.pow 2 s.n)) (Nat.pow 2 s.shift))) = s.recognize h := by
    apply Bool.eq_iff_iff.mpr
    simp only [Sheet.recognize,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,decide_eq_true_eq]
    rfl
  have test : (Nat.ble (Nat.mod u 512) 349 = true) = (Lane.key u < 350) := by
    rw [Nat.ble_eq]
    change (Lane.key u ≤ 349) = (Lane.key u < 350)
    apply propext
    omega
  simp only [usualBid,Fast.one,usual,eq,Bool.cond_eq_ite,test]
  rfl

theorem runBids_eq (h : Tape) (x : Bool) (n u : ℕ) :
    runBids h x n u = Fast.stream h x n u := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    change (match usualBid h x u with
      | none => none
      | some b => (runBids h x n (u >>> bits u)).map (joinBid b)) = _
    simp only [Fast.stream,ih,usualBid_eq]
    rfl

theorem following_eq (p : Lane.Frame) (d : Bool) (j : Lane.Frame) :
    following p d j = p.next d j := by
  apply Bool.eq_iff_iff.mpr
  simp only [following,Lane.Frame.next,Tape.follows,Bool.and_eq_true,beq_iff_eq,Nat.ble_eq,
    Nat.beq_eq,decide_eq_true_eq,and_assoc]
  rfl

end Direct

end Packed

end Flex

end Detour.Library
end HP3D.Profile.Runs.Strip
