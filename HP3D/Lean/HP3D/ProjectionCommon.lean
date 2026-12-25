module

public import HP3D.ProjectionBalance

/-! The shared gap and run columns, including both fourth-order refinements. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

namespace Local
open Scan

namespace Batch

namespace Quotient
open Mask

def x (j : ℕ) := (planes j).pos
def paid := (planes 6).lng &&& ((planes 6).fl ||| (planes 6).fr)
def begins := neg (x 5) &&& x 6

set_option maxRecDepth 3000 in
theorem shared :
    expand 0 = (allBits) ∧
    expand 1 = ((planes 6).lng &&& neg paid) ∧
    expand 2 = (x 6) ∧
    expand 3 = (begins) ∧
    expand 4 = (paid) ∧
    expand 5 = (x 4 &&& x 5 &&& x 6) ∧
    expand 6 = (x 3 &&& x 4 &&& x 5 &&& x 6) ∧
    expand 7 = (x 4 &&& begins) ∧
    expand 23 = (x 2 &&& x 3 &&& neg (x 4) &&& x 5 &&& x 6) ∧
    expand 300 = (x 2 &&& x 3 &&& x 4 &&& x 5 &&& neg (x 6)) ∧
    expand 301 = (neg (x 3) &&& neg (x 4) &&& neg (x 5) &&& x 6) := by decide +kernel

structure Common (e : History.Edge) (a : Arc) : Prop where
  mass : feature 0 a = true
  miss : feature 1 a = (History.endLong e && !History.endF e)
  positive : feature 2 a = History.pos e 6
  start : feature 3 a = History.begins e
  matchF : feature 4 a = History.endF e
  three : feature 5 a = (History.pos e 4 && History.pos e 5 && History.pos e 6)
  four : feature 6 a = (History.pos e 3 && History.pos e 4 && History.pos e 5 && History.pos e 6)
  single : feature 7 a = History.singleton e
  gap : feature 23 a = (History.pos e 2 && History.pos e 3 && !History.pos e 4 && History.pos e 5 && History.pos e 6)
  group : feature 300 a = (History.pos e 2 && History.pos e 3 && History.pos e 4 && History.pos e 5 && !History.pos e 6)
  longRun : feature 301 a = (!History.pos e 3 && !History.pos e 4 && !History.pos e 5 && History.pos e 6)

theorem common (e : History.Edge) : Common e (image e) := by
  obtain ⟨c0,c1,c2,c3,c4,c5,c6,c7,c23,c300,c301⟩ := shared
  let i := chooseRow e
  have h := encodes e
  have u : i < size := h.1
  have v (j : ℕ) (s : j < 7) : (x j).testBit i = History.pos e ⟨j,s⟩ := (h.2 ⟨j,s⟩).pos
  have q : paid.testBit i = History.endF e := by
    have g := h.2 6
    rw [paid,Nat.testBit_and,Nat.testBit_or]
    exact congrArg₂ (· && ·) g.lng (congrArg₂ (· || ·) g.fl g.fr)
  have r : (planes 6).lng.testBit i = History.endLong e := (h.2 6).lng
  have b : begins.testBit i = History.begins e := by
    rw [begins,Nat.testBit_and,neg_read u,v 5 (by decide),v 6 (by decide)]
    rfl
  have a (j : ℕ) : feature j (image e) = (expand j).testBit i := (act u j).symm
  constructor <;> simp only [a,c0,c1,c2,c3,c4,c5,c6,c7,c23,c300,c301,
    Nat.testBit_and,neg_read u,q,r,b,(active i).mpr u,
    v 2 (by decide),v 3 (by decide),v 4 (by decide),v 5 (by decide),v 6 (by decide)] <;> rfl

end Quotient

end Batch
end Local
end
end HP3D.Profile
