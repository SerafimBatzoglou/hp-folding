module

public import HP3D.HistoryCover

/-! Evaluate Boolean window expressions on one bit per history. Right extensions supply deterministic unused positions. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

namespace Local
open Scan

namespace Batch

open Mask
def neg (v : ℕ) := allBits ^^^ v
theorem neg_read {i : ℕ} (h : i < size) (x : ℕ) :
    (neg x).testBit i = !(x.testBit i) := by
  rw [neg,Nat.testBit_xor,(active i).mpr h]
  cases x.testBit i <;> rfl

def Plane.reverse (v : Plane) : Plane := ⟨v.pos,v.lng,v.br,v.bl,v.fr,v.fl⟩

def atom (v : Plane) : Atom → ℕ
  | .positive => v.pos
  | .long => v.lng
  | .single => v.pos &&& neg v.lng
  | .left => v.fl
  | .right => v.fr

def advance (s : Label) : Label :=
  let k : Fin 3 := if s.fr || s.br then if s.kind = 0 then 2 else 0 else 1
  ⟨k,s.fr,false,s.br,s.fr && !s.br⟩

def Plane.advance (v : Plane) : Plane :=
  let r := v.fr ||| v.br
  ⟨neg r ||| neg v.pos,r &&& neg v.pos,v.fr,0,v.br,v.fr &&& neg v.br⟩

variable {i : ℕ} {v : Plane} {s : Label}

theorem Models.reverse (h : Models i v s) : Models i v.reverse s.reverse :=
  ⟨h.pos,h.lng,h.br,h.bl,h.fr,h.fl⟩

theorem Models.atom (h : Models i v s) (l : i < size) (p : Atom) :
    (Batch.atom v p).testBit i = p.decode s := by
  cases p
  · exact h.pos
  · rw [Batch.atom,Nat.testBit_and,neg_read l,h.lng,h.pos,Atom.decode]
    change _ = decide (s.kind = 1)
    generalize s.kind = t
    fin_cases t <;> decide
  · exact h.lng
  · exact h.fl
  exact h.fr

theorem Models.advance (h : Models i v s) (l : i < size) :
    Models i v.advance (Batch.advance s) := by
  constructor
  · simp only [Plane.advance,Batch.advance,Nat.testBit_or,neg_read l,h.pos,h.fr,h.br]
    split_ifs <;> grind
  · simp only [Plane.advance,Batch.advance,Nat.testBit_and,Nat.testBit_or,neg_read l,h.pos,h.fr,h.br]
    split_ifs <;> grind
  · exact h.fr
  · simp [Plane.advance,Batch.advance]
  · exact h.br
  simp only [Plane.advance,Batch.advance,Nat.testBit_and,neg_read l,h.fr,h.br]

def packed (r : Block) : Expr → ℕ → ℕ
  | .atom p,j => atom (r j) p
  | .lit b,_ => if b then allBits else 0
  | .inv x,j => neg (packed r x j)
  | .both x y,j => packed r x j &&& packed r y j
  | .either x y,j => packed r x j ||| packed r y j
  | .back x,j => packed r x (j-1)
  | .step x,j => packed r x (j+1)

theorem packed_read {r : Block} {w : ℕ → Label} (l : i < size)
    (h : ∀ j, Models i (r j) (w j)) (x : Expr) (j : ℕ) :
    (packed r x j).testBit i = x.value w j := by
  induction x generalizing j with
  | atom p => exact (h j).atom l p
  | lit b => cases b <;> simp [packed,Expr.value,(active i).mpr l]
  | inv x ih => rw [packed,neg_read l,ih]; rfl
  | both x y a b => rw [packed,Nat.testBit_and,a,b]; rfl
  | either x y a b => rw [packed,Nat.testBit_or,a,b]; rfl
  | back x ih => exact ih _
  | step x ih => exact ih _

end Batch
end Local
end
end HP3D.Profile
