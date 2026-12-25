module

public import HP3D.StripSegment

/-! Build all but the last exit of a dense stack, leaving a continuation at the opposite phase for an even number of layers. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


namespace Detour.Library.Dense

def zeros (n : ℕ) := List.replicate n false

theorem zeros_add (m n : ℕ) : zeros (m+n)=zeros m ++ zeros n := List.replicate_add ..

theorem width (i : ℕ) : 1 ≤ span i := by unfold span; omega

def block (p : Bool) (i : ℕ) (f : Flags) (v : ℕ) (h : f ≠ []) : Call :=
  ⟨index p i,zeros (span i-1),f,0,v,allowed p i,h⟩

theorem full (p : Bool) (i : ℕ) (f : Flags) (v : ℕ) (h : f ≠ []) :
    (block p i f v h).amount=pay i+v := by
  change (row p i).meter+0+v=_
  rw [paid,Nat.add_zero]

variable {M i j k v : ℕ} {p q : Bool} {t : Flags}

theorem step (m : 1185 ≤ M) (p : Bool) (i j : ℕ) :
    Segment M (index p i) (index (!p) j) (zeros (span i)) (pay i+cross i j) := by
  let c := block p i [false] (cross i j) (by simp)
  have g : c.Ends (index (!p) j) := by
    apply Call.Ends.plain
    · change (row p i).legal (row (!p) j) [false]
      rw [Panel.legal,(facts p i).2.2.1,(facts (!p) j).2.1]
      cases p <;> simp [Bend.allowed]
    change cross i j ≤ (row p i).across (row (!p) j) + _
    rw [across]
    omega
  have a : c.amount=pay i+cross i j := full ..
  have b : c.word=zeros (span i) := by
    change zeros (span i-1) ++ zeros 1=_
    rw [← zeros_add,Nat.sub_add_cancel (width i)]
  have e : c.amount ≤ M := by
    have y : pay i ≤ 897 := cap_meter _
    have z : cross i j ≤ 288 := cap_cross ..
    omega
  rw [← b,← a]
  exact Segment.one g e

theorem thread (m : 1185 ≤ M) (p q : Bool) (i : ℕ) (l : List ℕ)
    (parity : p=q ↔ l.length%2=0)
    (endStep : ∀ r, Segment M (index q r) k (zeros (span r-1)++t) (pay r+v)) :
    Segment M (index p i) k (zeros (size (i::l)-1)++t) (gross (i::l)+v) := by
  induction l generalizing i p with
  | nil =>
    have := parity.mpr rfl
    subst p
    simpa [size,gross,next] using endStep i
  | cons j l ih =>
    have a : (!p)=q ↔ l.length%2=0 := by
      rw [List.length_cons] at parity
      cases p <;> cases q <;> simp at parity ⊢ <;> omega
    have r := (step m p i j).join (ih (!p) j a)
    have b : 1 ≤ size (j::l) := by rw [size]; have := width j; omega
    rw [gross,next,size,show span i + size (j::l)-1=span i+(size (j::l)-1) by omega,
      zeros_add,List.append_assoc,add_assoc (pay i + cross i j)]
    exact r

end Detour.Library.Dense

end HP3D.Profile.Runs.Strip
