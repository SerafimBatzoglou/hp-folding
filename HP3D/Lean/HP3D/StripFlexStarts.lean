module

public import HP3D.StripFlexEntry

/-! Initial records supply both the short-word alternative and the stop predicate for the next block. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles

namespace Detour.Library

namespace Flex
open Train Burst

namespace Packed
open Burst.Lane HP3D.Wide

def short : Credit := fun j r => j=Bare.index false ∧ r=0

def offers (q : Plan) (bank : Bank) : Offers := fun w b =>
  (w.length<4 ∧ b=short) ∨ ∃ c ∈ bank 0, w=(summary c).head.window ∧ b=entry q (summary c)

def complete (bank : Bank) := ∀ x y z a : Bool,
  (bank 0).any fun c => decide ((summary c).head.window=[x,y,z,a])

def initialOK (bank : Bank) := (bank 0).all (fun c => acceptable (summary c))

variable {q : Plan} {bank : Bank}

theorem first {c : ℕ} (h : initialOK bank) (p : c ∈ bank 0) : acceptable (summary c) :=
  List.all_eq_true.mp h _ p

theorem admissible (q : Plan) (h : initialOK bank) :
    ∀ c ∈ bank 0, Ready q (offers q bank) (summary c) := by
  intro c e
  have g := Bool.and_eq_true_iff.mp (first h e)
  exact ⟨Lane.checked g.1,0,fun _ _ _ _ => .stop (b:=entry q (summary c))
    (.inr ⟨c,e,rfl,rfl⟩) (fun _ _ l => l)⟩

theorem open_all (q : Plan) (h : initialOK bank) (p : complete bank) :
    ∀ w : Flags, w.length ≤ 4 →
    ∃ b, offers q bank w b ∧ ∀ i r, b i r → r ≤ (1048576 : ℕ) := by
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
    refine ⟨entry q (summary c),.inr ⟨c,d,(of_decide_eq_true g).symm,rfl⟩,?_⟩
    exact ceiling (Lane.checked (Bool.and_eq_true_iff.mp (first h d)).1)

theorem last_bare (q : Plan) (h : initialOK bank) :
    ∀ w d, offers q bank w d → ∃ p r, d (Bare.index p) r ∧ -(1048576:ℤ) ≤ r := by
  rintro w d (⟨_,rfl⟩|⟨c,m,_,rfl⟩)
  · exact ⟨false,0,⟨rfl,rfl⟩,by decide⟩
  exact fallback q (first h m)

end Packed

end Flex

end Detour.Library
end HP3D.Profile.Runs.Strip
