module

public import HP3D.WindowTransfers

/-! Compile the source and target decisions without assuming that any combination of matching bits is impossible. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

namespace Local
open Scan

open Scene Lower.Patch
namespace Mask
open Expr

namespace Lateral
open Scene.Side.Table

def mux (x y z : Expr) := either (both x y) (both (inv x) z)
theorem select (x y z : Expr) (a : Gaps) (i : ℕ) : (mux x y z).input a i =
    if x.input a i then y.input a i else z.input a i := by
  change (x.input a i && y.input a i || !x.input a i && z.input a i) = _
  cases x.input a i <;> simp

def origin (s : Source) :=
  let h := fun t => lit (s == t)
  mux d
    (mux (step d) (mux f (h .firstD) (h .laterD))
      (mux (step one) (mux f (h .firstW) (h .laterW)) (mux f (h .firstA) (h .laterA))))
    (h .off)

def data (a : Gaps) (i : ℕ) : Side.Table.Bits := fun t => t a i

theorem origin_read (r : Rule) : (origin r.source).input = r.sourceTest := by
  funext a i
  change _ = (r.source == src (data a i))
  simp only [origin,select,src,apply_ite (fun t => r.source == t)]
  rfl

def fromKind (h : Kind → Expr) := mux m
  (mux pos
    (mux d
      (mux f (mux (step one) (h .firstOne) (h .firstLong))
        (mux (step one) (h .lateOne) (h .lateLong)))
      (mux one (h .single) (h .matched)))
    (mux (back (give false)) (h .left)
      (mux (step (give true)) (h .right) (h .neither))))
  (h .openSlot)

theorem from_read (h : Kind → Expr) (a : Gaps) (i : ℕ) :
    (fromKind h).input a i = (h (kind (data a i))).input a i := by
  have g₀ : (back (give false)).input = donorMask false := by rw [input,give_read]; rfl
  have g₁ : (step (give true)).input = donorMask true := by rw [input,give_read]; rfl
  have split (x : Bool) (k l : Kind) :
      (h (if x then k else l)).input a i =
      if x then (h k).input a i else (h l).input a i := by split <;> rfl
  simp only [fromKind,select,kind,g₀,g₁,split]
  rfl

def prevExpr (h : Previous → Expr) :=
  mux (back d) (h .miss) (mux (back m) (h .busy) (h .free))
def prior (b : Side.Table.Bits) : Previous := if b (previous missed) then .miss else
  if b (previous reserved) then .busy else .free

theorem prev_read (h : Previous → Expr) (a : Gaps) (i : ℕ) :
    (prevExpr h).input a i = (h (prior (data a i))).input a i := by
  have split (x : Bool) (k l : Previous) :
      (h (if x then k else l)).input a i =
      if x then (h k).input a i else (h l).input a i := by split <;> rfl
  simp only [prevExpr,select,prior,split]
  rfl

def destination (q : Target → Bool) :=
  fromKind fun k => prevExpr fun p => mux (step m) (lit (q ⟨k,p,true⟩)) (lit (q ⟨k,p,false⟩))

theorem dest_read (r : Rule) :
    (destination r.target).input = r.targetTest := by
  funext a i
  rw [destination,from_read,prev_read,select]
  let k := kind (data a i)
  let p := prior (data a i)
  change (if (step m).input a i then r.target ⟨k,p,true⟩ else r.target ⟨k,p,false⟩) =
    r.target ⟨k,p,(step m).input a i⟩
  cases (step m).input a i <;> rfl

end Lateral

end Mask
end Local
end
end HP3D.Profile
