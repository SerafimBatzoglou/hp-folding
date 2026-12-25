module
public import TriAPX.ContactField

/-! Shortcuts in a single chord. Closed intervals may meet at an
endpoint. The endpoints survive, the strict interiors disappear. -/
@[expose] public section
namespace TriAPX
open Finset

structure Skips {w : Word} (f : Fold w) (l r : Idx w) where
  edges : Finset (Edge w)
  contact : ∀ a ∈ edges, a ∈ f.contacts
  within : ∀ a ∈ edges, l ≤ a.1 ∧ a.2 ≤ r
  separate : ∀ a ∈ edges, ∀ b ∈ edges, a ≠ b → a.2 ≤ b.1 ∨ b.2 ≤ a.1

namespace Skips
variable {w : Word} {f : Fold w} {l r j : Idx w} {s : ℕ}

def empty (f : Fold w) (l r : Idx w) : Skips f l r where
  edges := ∅
  contact := by simp
  within := by simp
  separate := by simp

variable (K : Skips f l r)

def keep := Icc l r \ K.edges.biUnion fun a => Ioo a.1 a.2

theorem uncut : (empty f l r).keep = Icc l r := by simp [keep,empty]

def correction : FaceField := fun z i => ∑ e ∈ K.edges, f.potential e z i

theorem travel (z : Site) (i : Ray) :
    K.correction z i = K.correction (move z i) (before (opp i)) := by
  exact sum_congr rfl fun a _ => f.travels a z i

theorem jump (z : Site) (i : Ray) :
    jumpAt K.correction z i = ∑ a ∈ K.edges, jumpAt (f.potential a) z i := by
  simp only [jumpAt,correction,sum_sub_distrib]

theorem missing (inside : l ≤ j ∧ j ≤ r) (no : j ∉ K.keep) :
    ∃ a ∈ K.edges, a.1 < j ∧ j < a.2 := by
  by_contra bad
  apply no
  refine mem_sdiff.mpr ⟨mem_Icc.mpr inside,?_⟩
  intro h
  obtain ⟨a,m,k⟩ := mem_biUnion.mp h
  exact bad ⟨a,m,mem_Ioo.mp k⟩

variable (tail : Tailed w s)
include tail

theorem far (out : j < l ∨ r < j) (i : Ray) :
    K.correction (f.pos j) i = 0 := by
  apply sum_eq_zero
  intro a m
  obtain ⟨u,v⟩ := K.within a m
  exact f.external_zero tail (out.imp (fun h => lt_of_lt_of_le h u) (fun h => lt_of_le_of_lt v h)) i

theorem removed {a : Edge w} (m : a ∈ K.edges) (u : a.1 < j) (v : j < a.2) (i : Ray) :
    jumpAt K.correction (f.pos j) i = f.backbone j i := by
  rw [K.jump,sum_eq_single a]
  · exact f.inner_jump (K.contact a m) u v i
  · intro b n ne
    exact f.external_jump tail ((K.separate a m b n ne.symm).imp
      (fun h => lt_of_lt_of_le v h) (fun h => lt_of_le_of_lt h u)) i
  exact fun no => (no m).elim

end Skips
end TriAPX
