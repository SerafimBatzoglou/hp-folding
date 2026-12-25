module

public import SquareFold.MixedLayout
public import SquareFold.DirectedHistory

/-! Group from the high end on reflected partner coordinates.
In increasing physical order, the singleton is last in its cluster.
The local condition below suffices to track singleton use both ways. -/
@[expose] public section
namespace SquareFold.Mixed
open Alignment Alignment.Match
open SquareFold.Directed (extraL extraR GapCode side leadL leadR trailing)
open Replay (Feed)
variable {n : ℤ} {x y : Offer} {old : Bool}

def Clear (m : Offer) (bit : Bool) : Prop :=
  bit = true → m.centerLeft = true ∨ m.singleton = true

def Entry (n : ℤ) (x y : Offer) : Prop :=
  let d := entryX n x y
  let e := entryY n x y
  if x.centerLeft = y.centerLeft then
    d%2 = 0 ∧ e%2 = 0 ∧ 4 ≤ d ∧ 2 ≤ e ∧
      (e = 2 → (if x.centerLeft then y.singleton else x.singleton) = false)
  else d%2 = 1 ∧ e%2 = 1 ∧ 3 ≤ d ∧ 3 ≤ e

structure Letter (n : ℤ) (x y : Offer) (old : Bool) (f : Feed) (D E : ℤ) : Prop where
  a : f.a = D :: trailing (extraL y)
  b : f.b = E :: trailing (extraR y)
  l : GapCode D (leadL n x y)
  r : GapCode E (leadR n x y)
  allowed : f ∈ inputs (side x) old
  mode : f.mode = side y
  pay : f.price = startPrice y
  clear : Clear y (seen old f)

theorem code (q : Entry n x y) (ok : Clear x old) :
    ∃ D E, GapCode D (entryX n x y) ∧ GapCode E (entryY n x y) ∧
      label y.centerLeft D E (!y.singleton) ∈ inputs (side x) old ∧
      Clear y (seen old (label y.centerLeft D E (!y.singleton))) := by
  unfold Clear at ok
  unfold Entry at q
  simp only [side,Clear]
  dsimp only at q
  split at q
  · rename_i same
    obtain ⟨p,r,d,e,small⟩ := q
    refine ⟨4,if entryY n x y = 2 then 2 else 4,by unfold GapCode; omega,
      by unfold GapCode; split <;> omega,?_⟩
    by_cases eq : entryY n x y = 2
    · rw [ite_eq_left eq]
      have short := small eq
      rw [same] at short ok ⊢
      cases h : y.centerLeft <;> cases k : y.singleton <;> cases a : x.singleton <;> cases old <;>
        simp [h,k,a] at ok short ⊢ <;> decide
    rw [same,ite_eq_right eq]
    cases y.centerLeft <;> cases y.singleton <;> cases old <;> decide
  rename_i sw
  obtain ⟨p,r,d,e⟩ := q
  refine ⟨3,3,by unfold GapCode; omega,by unfold GapCode; omega,?_⟩
  cases hx : x.centerLeft <;> cases hy : y.centerLeft <;> cases y.singleton <;> cases old <;>
    first | decide | simp [hx,hy] at sw

theorem letter (q : Entry n x y) (ok : Clear x old) :
    ∃ f D E, Letter n x y old f D E := by
  obtain ⟨D,E,u,v,c,g⟩ := code q ok
  let f := label y.centerLeft D E (!y.singleton)
  have mode : f.mode = side y := by unfold f label side; cases y.centerLeft <;> rfl
  have pay : f.price = startPrice y := by unfold f label startPrice; cases y.singleton <;> rfl
  have a := Directed.tails y D E
  cases h : y.centerLeft with
  | false =>
    have e : entryX n x y = leadR n x y ∧ entryY n x y = leadL n x y := by
      cases i : x.centerLeft <;> simp [entryX,entryY,leadL,leadR,extraL,extraR,h,i]
    rw [e.1] at u
    rw [e.2] at v
    refine ⟨f,E,D,⟨?_,?_,v,u,c,mode,pay,g⟩⟩
    · unfold f; rw [← a.1,h]; rfl
    unfold f; rw [← a.2,h]; rfl
  | true =>
    have e : entryX n x y = leadL n x y ∧ entryY n x y = leadR n x y := by
      cases i : x.centerLeft <;> simp [entryX,entryY,leadL,leadR,extraL,extraR,h,i]
    rw [e.1] at u
    rw [e.2] at v
    refine ⟨f,D,E,⟨?_,?_,u,v,c,mode,pay,g⟩⟩
    · unfold f; rw [← a.1,h]; rfl
    unfold f; rw [← a.2,h]; rfl

end SquareFold.Mixed
