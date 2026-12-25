module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Data.Int.Basic

/-! The unpinned triangular lattice folding problem. Every index of the explicit list is a site.
The score counts each nonconsecutive adjacent H pair just once. -/

@[expose] public section

namespace TriAPX

abbrev Site := ℤ × ℤ

def dirs : Finset Site := {(1,0), (-1,0), (0,1), (0,-1), (1,1), (-1,-1)}

theorem card_dirs : dirs.card = 6 := by decide +kernel
theorem zero_not_dir : (0 : Site) ∉ dirs := by decide +kernel

def Adj (p q : Site) : Prop := q - p ∈ dirs
instance (p q : Site) : Decidable (Adj p q) := inferInstanceAs (Decidable (q - p ∈ dirs))

theorem Adj.ne {p q : Site} (h : Adj p q) : p ≠ q := by
  rintro rfl
  exact zero_not_dir (sub_self p ▸ (show p - p ∈ dirs from h))

theorem Adj.symm {p q : Site} (h : Adj p q) : Adj q p := by
  have neg : ∀ v ∈ dirs, -v ∈ dirs := by decide +kernel
  simpa only [Adj, neg_sub] using neg (q-p) h

theorem Adj.translate {p q : Site} (h : Adj p q) (v : Site) : Adj (p-v) (q-v) := by
  simpa only [Adj, sub_sub_sub_cancel_right] using h

inductive Letter where
  | H
  | P
  deriving DecidableEq, Repr

abbrev Word := List Letter
abbrev Idx (w : Word) := Fin w.length

def hs (w : Word) : Finset (Idx w) :=
  Finset.univ.filter (fun i => w.get i = .H)

@[simp] theorem mem_hs {w : Word} {i : Idx w} : i ∈ hs w ↔ w.get i = .H := by
  simp [hs]

structure Fold (w : Word) where
  pos : Idx w → Site
  avoid : Function.Injective pos
  step : ∀ i j, i.val + 1 = j.val → Adj (pos i) (pos j)

namespace Fold
variable {w : Word} (f : Fold w)

def black : Finset Site := (hs w).image f.pos

def neighbors : Finset (Idx w × Idx w) :=
  ((hs w) ×ˢ (hs w)).filter (fun ij => Adj (f.pos ij.1) (f.pos ij.2))

def contacts : Finset (Idx w × Idx w) :=
  f.neighbors.filter (fun ij => ij.1.val + 1 < ij.2.val)

def score : ℕ := f.contacts.card

theorem mem_contacts {i j : Idx w} :
    (i,j) ∈ f.contacts ↔ w.get i = .H ∧ w.get j = .H ∧
      Adj (f.pos i) (f.pos j) ∧ i.val + 1 < j.val := by
  simp [contacts, neighbors, and_assoc]

theorem card_black : f.black.card = (hs w).card :=
  Finset.card_image_of_injective _ f.avoid

@[simp] theorem pos_black {i : Idx w} : f.pos i ∈ f.black ↔ i ∈ hs w := by
  simp [black, Finset.mem_image, f.avoid.eq_iff]

end Fold

structure Instance where
  word : Word
  target : ℕ

def Yes (I : Instance) : Prop := ∃ f : Fold I.word, I.target ≤ f.score

end TriAPX
