module

public import HP3D.StripBurstEntrance

/-! A four-flag restart table defines all the offers, with one bare offer for every shorter window. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles

namespace Detour.Library

namespace Burst.Lane
open HP3D.Wide

open Train

namespace Run

def short : Credit := fun j r => j=Bare.index false ∧ r=0

def offers (t : Bool → List Shape) (bank : Bank) : Offers := fun w b =>
  (w.length<4 ∧ b=short) ∨ ∃ c ∈ bank 0, w=(summary c).head.window ∧ b=startCredit t (summary c)

def complete (bank : Bank) := ∀ x y z a : Bool,
  (bank 0).any fun c => decide ((summary c).head.window=[x,y,z,a])

def initialOK (bank : Bank) := (bank 0).all (fun c => acceptable (summary c))

variable {t : Bool → List Shape} {bank : Bank}

theorem first {c : ℕ} (h : initialOK bank) (p : c ∈ bank 0) : acceptable (summary c) :=
  List.all_eq_true.mp h _ p

theorem admissible (t : Bool → List Shape) (h : initialOK bank) :
    ∀ c ∈ bank 0, Ready t (offers t bank) (summary c) := by
  intro c e
  have g := Bool.and_eq_true_iff.mp (first h e)
  exact ⟨checked g.1,0,.inl ⟨startCredit t (summary c),
    .inr ⟨c,e,rfl,rfl⟩,fun _ _ l => l⟩⟩

theorem open_all (a : Book t) (h : initialOK bank) (p : complete bank) :
    ∀ w : Flags, w.length ≤ 4 →
    ∃ b, offers t bank w b ∧ ∀ i r, b i r → r ≤ (1048576 : ℕ) := by
  intro w l
  by_cases e : w.length<4
  · refine ⟨short,.inl ⟨e,rfl⟩,?_⟩
    rintro _ _ ⟨_,rfl⟩
    decide
  cases w with
  | nil => simp at e
  | cons x ys =>
    obtain ⟨y,z,b,rfl⟩ := four_tail (show ys.length=3 by rw [List.length_cons] at e l;omega)
    obtain ⟨c,d,g⟩ := List.any_eq_true.mp (p x y z b)
    refine ⟨startCredit t (summary c),.inr ⟨c,d,(of_decide_eq_true g).symm,rfl⟩,?_⟩
    exact upper a (checked (Bool.and_eq_true_iff.mp (first h d)).1)

theorem last_bare (a : Book t) (b : HasBare t) (h : initialOK bank) :
    ∀ w d, offers t bank w d → ∃ p r, d (Bare.index p) r ∧ -(1048576:ℤ) ≤ r := by
  rintro w d (⟨_,rfl⟩|⟨c,m,_,rfl⟩)
  · exact ⟨false,0,⟨rfl,rfl⟩,by decide⟩
  exact fallback a b (first h m)

end Run

end Burst.Lane

end Detour.Library
end HP3D.Profile.Runs.Strip
