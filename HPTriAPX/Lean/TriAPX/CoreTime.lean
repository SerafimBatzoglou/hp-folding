module
public import TriAPX.KeyTime

/-! Compute the column rank by testing the keys of every potential
predecessor. Inactive variables never contribute. -/
@[expose] public section
namespace TriAPX.Program
open CubicHP.Machine CubicHP.Machine.Stack CubicHP.Amplify Finset Code
open Formula Patch.Dimensions

namespace Ready
variable {U R : Type} {k : U → R} {x : U → Tape} {v n : U → ℕ}
  {F : ∀ u, Formula (v u) (n u)} {i : ∀ u, Fin (n u)} (h : Ready k x F)
include h

theorem core {c : ∀ u, (F u).Core} (p : Count k x (fun u => (F u).key (c u))) :
    Count k x (fun u => ((F u).coreNumber (c u)).val) := by
  have d := tally h.vars (fun u j =>
    if j ∈ (F u).live ∧ j.val*(46*n u+1) < (F u).key (c u) then 1 else 0) (by
      intro W f z j src idx
      have h₁ := h.pull src
      have b := Check.lt (idx.mul h₁.block) (Pins.count_from p src)
      exact ((h₁.active (j := j) idx).and b).select (.const _ _ 1) (.const _ _ 0))
  have e := tally h.len (fun u j => ∑ t : Advance,
    if (F u).key (.inr (j,t)) < (F u).key (c u) then 1 else 0) (by
      intro W f z j src idx
      apply fixedSum univ (fun w t =>
        if (F (f w)).key (.inr (j w,t)) < (F (f w)).key (c (f w)) then 1 else 0)
      intro t
      exact (Check.lt ((h.pull src).adv (i := j) idx t)
        (Pins.count_from p src)).select (.const _ _ 1) (.const _ _ 0))
  exact (d.add e).congr fun u => (keysBefore (F u) (c u)).symm

theorem middle {c : ∀ u, (F u).Core} (p : Count k x (fun u => (F u).key (c u))) :
    Count k x (fun u => ((F u).numbering (c u,1)).val) :=
  ((Count.const _ _ 3).mul (h.core (c := c) p)).succ

theorem center (a : Count k x (fun u => (i u).val)) (t : Test) :
    Count k x (fun u => ((F u).numbering ((F u).center (i u) t,1)).val) :=
  h.middle (c := fun u => (F u).center (i u) t) (h.centerKey (i := i) a t)

theorem shift (a : Count k x (fun u => (i u).val)) (t : Test) :
    Signed k x (fun u => (F u).shift (i u) t) := by
  rcases t with j|⟨b,l⟩
  · have e : Fast k x (fun u => [((F u (i u)).atLit j).positive]) :=
      (h.atLit (i := i) a j).second
    exact (Signed.const _ _ (200*(j.val : ℤ))).add
      (Signed.choose e (.const _ _ (-25)) (.const _ _ 25))
  exact .const _ _ (advanceOffset b l)

end Ready

variable {U R : Type} {k : U → R} {x : U → Tape} {A : U → Patch.Single}
  {i : ∀ u, Fin (A u).n} (h : Ready k x (fun u => (A u).F))
include h

theorem centerTime (a : Count k x (fun u => (i u).val)) (t : Test) :
    Count k x (fun u => ((A u).book.center (i u) t).val) :=
  (Count.const _ _ 0).add (h.center (i := i) a t)

theorem testCell (a : Count k x (fun u => (i u).val)) (t : Test) :
    Signed k x (fun u => (A u).book.cell (i u) t) :=
  ((Signed.const _ _ 10000).mul (((Signed.nat (centerTime (A := A) (i := i) h a t)).add
    (.const _ _ 1)))).add (h.shift (i := i) a t)

theorem briefCell (a : Count k x (fun u => (i u).val)) (t : Advance) :
    Signed k x (fun u => (A u).book.shortCell (i u) t) :=
  ((Signed.const _ _ 10000).mul ((Signed.nat
    (centerTime (A := A) (i := i) h a (.inr t))).add (.const _ _ 1))).add (.const _ _ (-1))

end TriAPX.Program
