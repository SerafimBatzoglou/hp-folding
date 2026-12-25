module

public import HP3D.WindowExpr

/-! Read the primary sheet tests, run flags, endcaps, exchange, and trades. The donor columns are expressed through their owners. -/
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

structure View where
  expr : Expr
  atPos : ℕ
  deriving DecidableEq

def View.valid (x : View) := decide (x.atPos ≤ 6) && x.expr.fits x.atPos
def View.read (x : View) (L : Limit) (b : Bool) :=
  History.freq L (x.expr.evaluate b x.atPos)

theorem View.rate {x : View} {p : Test} (e : x.expr.input = p) (v : x.valid)
    (L : Limit) (b : Bool) : freq L.rate b p = x.read L b := by
  obtain ⟨i,h⟩ := Bool.and_eq_true .. |>.mp v
  subst p
  exact frequency L b _ (of_decide_eq_true i) h

def pos := atom .positive
def one := atom .single
def lng := atom .long
def arrows := either (atom .left) (atom .right)
def d := both lng (inv arrows)
def m := either pos arrows
def f := both d (inv (back d))
def u := both one (inv (back m))
def vacant := inv m
def safe := both (both pos (inv f)) (inv u)
def mm := both m (step m)
def trail := both d (back d)
def startPair := both f (step d)
def lastTwo := both d (step (both d (inv (step d))))
def freeOne := both one (inv (back d))
def followOne := both one (back d)

def eqBit (b : Bool) (x : Expr) := if b then x else inv x
theorem bit (b : Bool) (x : Expr) (a : Gaps) (i : ℕ) :
    (eqBit b x).input a i = true ↔ b = x.input a i := by
  cases b
  · change (!x.input a i) = true ↔ false = _
    rw [Bool.not_eq_true',eq_comm]
  exact eq_comm

def give (b : Bool) := both (both (both lng arrows) (eqBit b (atom .left))) (inv (step d))

theorem give_read (b : Bool) : (give b).input = Release.give b := by
  funext a i
  change (_ && _ && (eqBit b (atom .left)).input a i && _) = _
  have e : (eqBit b (atom .left)).input a i = decide (Scan.left a i = b) := by
    rw [Bool.eq_iff_iff,bit,decide_eq_true_eq,eq_comm]
    rfl
  rw [e]; rfl

def dLong := bothAt missed (after Profile.long)

/-- Indices of the signed polynomial in the sheet estimate. -/
def basic : ℕ → View
  | 0 => ⟨d,3⟩
  | 1 => ⟨m,3⟩
  | 2 => ⟨both d (step d),3⟩
  | 3 => ⟨mm,3⟩
  | 4 => ⟨both d (step lng),3⟩
  | 5 => ⟨f,3⟩
  | 6 => ⟨both f (step one),3⟩
  | 7 => ⟨u,3⟩
  | 8 => ⟨both m (inv u),3⟩
  | 9 => ⟨both vacant (back vacant),3⟩
  | 10 => ⟨both startPair (inv (step (step d))),3⟩
  | 12 => ⟨both f (step lastTwo),2⟩
  | 15 => ⟨back (give false),3⟩
  | 16 => ⟨step (give true),3⟩
  | 17 => ⟨vacant,3⟩
  | 18 => ⟨both f (step lng),3⟩
  | 19 => ⟨safe,3⟩
  | 20 => ⟨both f (step (both d (step lastTwo))),2⟩
  | 27 => ⟨both trail (step d),3⟩
  | 28 => ⟨startPair,3⟩
  | 29 => ⟨trail,3⟩
  | 30 => ⟨both trail (back trail),3⟩
  | 31 => ⟨both trail (inv (back trail)),3⟩
  | 32 => ⟨either mm u,3⟩
  | 33 => ⟨both mm (inv u),3⟩
  | 36 => ⟨both trail (step one),3⟩
  | 37 => ⟨both (both d (step lng)) (inv (step d)),3⟩
  | 38 => ⟨both freeOne (inv (step m)),3⟩
  | 39 => ⟨both followOne (inv (step m)),3⟩
  | 40 => ⟨both (both m (inv pos)) (inv (step m)),3⟩
  | 41 => ⟨both safe (step safe),3⟩
  | 42 => ⟨freeOne,3⟩
  | 43 => ⟨followOne,3⟩
  | 44 => ⟨inv d,3⟩
  | 45 => ⟨both safe (step (both m (step (both m (step safe))))),3⟩
  | 62 => ⟨both m (inv safe),3⟩
  | _ => ⟨lit false,3⟩

theorem separate (L : Limit) (b : Bool) :
    freq L.rate b singleD = freq L.rate b missed - freq L.rate b dLong := by
  rw [eq_sub_iff_add_eq]
  apply ((Avg.test L (oriented b singleD)).add (Avg.test L (oriented b dLong))).unique
  apply (Avg.test L (oriented b missed)).congr
  have h (a : Gaps) (i : ℕ) : indicator missed a i =
      indicator singleD a i + indicator dLong a i := by
    by_cases v : missed a i
    · have q := next_positive v
      simp only [indicator,singleD,dLong,bothAt,v,Bool.true_and,oneNext,after,
        Profile.long,decide_eq_true_eq,ite_true]
      split_ifs <;> norm_num <;> omega
    simp [indicator,singleD,dLong,bothAt,v]
  intro a i
  cases b
  · exact h a i
  exact h a.reverse (a.length-1-i)

end Mask
end Local
end
end HP3D.Profile
