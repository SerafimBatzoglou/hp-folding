module

public import FccHP.SourceMotion

/-! Keep a finite window centered on the current head. Boundary errors cannot reach the output region. -/
@[expose] public section
namespace FccHP.Source
open Turing TM0 NPComplete.CookLevin
open Format (Data)
variable {u a : Data} {m n t k : ℕ} {X Y : Type}

abbrev Axis (r : ℕ) := Fin (r+r+1)

def loc (r : ℕ) (i : ℤ) : Axis r :=
  if h : (r+i).toNat < r+r+1 then ⟨_,h⟩ else ⟨0,by omega⟩

def offset (r : ℕ) (j : Axis r) : ℤ := j.val - (r:ℤ)

theorem inside (r : ℕ) (i : ℤ) (hl : -(r:ℤ) ≤ i) (hr : i ≤ r) :
    offset r (loc r i) = i := by
  simp [offset,loc,show (r+i).toNat < r+r+1 by omega]
  omega

abbrev Row (D : Device) (r : ℕ) := Axis r → Cell D

variable (D : Device) (r : ℕ)

def seed (l : Data) : Row D r := fun j =>
  (initState D,if offset r j < 0 then none else l[(offset r j).toNat]?)

def advance (v : Row D r) : Row D r := fun j =>
  let h := v (loc r 0)
  localRule D (decide (offset r j = 0)) h (v (loc r (offset r j + shift D h)))

def Tracks (n : ℕ) (v : Row D r) (c : Config D) : Prop :=
  c.q ∈ D.S ∧ ∀ j : ℤ, (n:ℤ)-r ≤ j → j ≤ (r:ℤ)-n → v (loc r j) = observe D c j

theorem seed_ok (l : Data) : Tracks D r 0 (seed D r l) (init (tapeSymbols l)) := by
  refine ⟨D.supports.1,?_⟩
  intro j a b
  simp only [seed,inside r j (by omega) (by omega),observe,init]
  have e : restrict D default = initState D :=
    Subtype.ext (restrict_ok D _ D.supports.1)
  rw [e]
  by_cases h : j < 0
  · rw [initial_left _ _ h,ite_eq_left h]
  rw [ite_eq_right h,← initial_right,Int.toNat_of_nonneg (by omega : 0 ≤ j)]

theorem advance_ok {v : Row D r} {c : Config D} (p : Tracks D r n v c) :
    Tracks D r (n+1) (advance D r v) (tick D c) := by
  refine ⟨supported D _ p.1,?_⟩
  intro j a b
  have h := unit D (observe D c 0)
  simp only [advance,inside r j (by omega) (by omega),p.2 0 (by omega) (by omega)]
  rw [p.2 _ (by omega) (by omega),motion D c p.1]

theorem run_ok (l : Data) (n : ℕ) :
    Tracks D r n ((advance D r)^[n] (seed D r l)) ((tick D)^[n] (init (tapeSymbols l))) := by
  induction n with
  | zero => exact seed_ok D r _
  | succ _ ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact advance_ok _ _ ih

end FccHP.Source
