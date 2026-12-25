module

public import HP3D.SixTraverse

/-! Lay out one row inside each of n equal HP intervals on a half. Reserve P gaps on both sides before trimming to whole retained runs. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

open Returns Columns Parse Accounts Pads
noncomputable section
namespace Sweep

def direction (f : Bool) (i : ℕ) : Bool := if i%2=0 then !f else f
def level (f : Bool) (i : ℕ) : ℤ := Prism.sign f i

theorem step (f : Bool) (i : ℕ) :
    direction f (i+1) = !(direction f i) := by
  unfold direction
  cases f <;> split_ifs <;> first | rfl | omega

theorem step_level (f : Bool) (i : ℕ) : level f i + 1 = level f (i+1) ∨
    level f (i+1)+1 = level f i := by
  cases f <;> simp [level,Prism.sign]

theorem level_inj (f : Bool) : Function.Injective (level f) := by
  intro i j t
  cases f <;> simp [level,Prism.sign] at t <;> exact t

theorem span_le (a : Gaps) : a.length ≤ Lower.span a := by
  unfold Lower.span
  induction a with
  | nil => exact le_rfl
  | cons m a ih => simp [body]; omega

variable {t : Sample} {n s B P w : ℕ}

def dir (n : ℕ) (f : Bool) (i : Fin n) := direction f i.val

structure Slots (F : FaceRows (Fin n) t) (f : Bool) (w B P : ℕ) (b : Gaps) : Prop where
  size : b.length+1=n*B
  safe : n+7 ≤ P
  atLevel : ∀ i, F.level i=level f i.val
  slack : ∀ i, w+n+7 ≤ (F.panel i).line.len+P
  place : ∀ i, ∃ x y : Gaps, b=x++orient (dir n f i) (F.panel i).line.word++y ∧
    i.val*B+P ≤ x.length ∧ x.length+(F.panel i).line.word.length+P ≤ (i.val+1)*B

variable {F : FaceRows (Fin n) t} {f : Bool} {a : Fin n → Fin s} {b : Gaps}

theorem Slots.short (g : Slots F f w B P b) (h : Prism.Fits w n f F a)
    (i : Fin n) (r : Bool) : (port F a w i r).cost+n+4 ≤ P := by
  have := g.slack i
  have := port_cost h i r
  omega

theorem Slots.near (g : Slots F f w B P b) (a : Fin n → Fin s) {i j : Fin n}
    (e : j.val=i.val+1) :
    (port F a w i (!(dir n f i))).Close (port F a w j (dir n f j)) := by
  left
  unfold port dir
  rw [(port_data ..).1,(port_data ..).1,(port_data ..).2,(port_data ..).2,g.atLevel,g.atLevel,
    e,step]
  exact ⟨rfl,step_level ..⟩

end Sweep
end

end Tiles

end HP3D.Profile.Runs
