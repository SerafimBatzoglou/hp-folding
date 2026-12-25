module
public import TriAPX.Markers

/-! A deterministic matching algorithm on the explicit word and fold.
Keep a candidate if it is the first contact at both of its blocks. -/
@[expose] public section
namespace TriAPX
open Finset
abbrev Edge (w : Word) := Idx w × Idx w
variable {w : Word}

def ends (a : Edge w) : Finset (Idx w) := {a.1,a.2}

def roots (a : Edge w) : Finset (Idx w) := {root w a.1,root w a.2}

def rankEdge (a : Edge w) := a.1.val * w.length + a.2.val

theorem rank_inj : Function.Injective (rankEdge (w := w)) := by
  have lt (a b : Edge w) (h : a.1.val < b.1.val) : rankEdge a < rankEdge b := by
    have t := Nat.mul_le_mul_right w.length h
    change (a.1.val+1)*w.length ≤ b.1.val*w.length at t
    rw [Nat.add_mul,one_mul] at t
    unfold rankEdge
    omega
  intro a b eq
  have e : a.1.val = b.1.val :=
    le_antisymm (le_of_not_gt fun h => (lt b a h).ne eq.symm)
      (le_of_not_gt fun h => (lt a b h).ne eq)
  unfold rankEdge at eq
  rw [e] at eq
  exact Prod.ext (Fin.ext e) (Fin.ext (Nat.add_left_cancel eq))

namespace Fold
variable (f : Fold w)

def candidates := f.contacts.filter fun a =>
  root w a.1 ≠ root w a.2 ∧ roots a ⊆ markers w ∧
    (block w (root w a.1)).card = (block w (root w a.2)).card

def scan := f.candidates.filter fun a =>
  ∀ b ∈ f.candidates, ¬Disjoint (roots a) (roots b) → rankEdge a ≤ rankEdge b

theorem scanned {a : Edge w} (ha : a ∈ f.scan) :
    a ∈ f.contacts ∧ root w a.1 ≠ root w a.2 ∧ roots a ⊆ markers w ∧
      (block w (root w a.1)).card = (block w (root w a.2)).card :=
  mem_filter.mp (mem_filter.mp ha).1

theorem scan_unique : (↑f.scan : Set (Edge w)).PairwiseDisjoint roots := by
  intro a ha b hb ne
  obtain ⟨m,u⟩ := mem_filter.mp (show a ∈ f.scan from ha)
  obtain ⟨n,v⟩ := mem_filter.mp (show b ∈ f.scan from hb)
  by_contra bad
  exact ne (rank_inj (le_antisymm (u b n bad) (v a m (fun d => bad d.symm))))

theorem scan_matching : (↑f.scan : Set (Edge w)).PairwiseDisjoint ends := by
  have map (a : Edge w) {i} (hi : i ∈ ends a) : root w i ∈ roots a := by
    simp only [ends,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl <;> simp [roots]
  intro a ha b hb ne
  exact disjoint_left.mpr fun _ hi hj =>
    disjoint_left.mp (f.scan_unique ha hb ne) (map _ hi) (map _ hj)

theorem scan_order (cap : Isolated w) {a : Edge w} (ha : a ∈ f.scan) :
    (root w a.1).val < (root w a.2).val := by
  obtain ⟨ct,ne,_⟩ := f.scanned ha
  obtain ⟨u,v,_,lt⟩ := (f.mem_contacts (i := a.1) (j := a.2)).mp ct
  have := root_mono cap (mem_hs.mpr u) (mem_hs.mpr v) (by omega)
  exact lt_of_le_of_ne this (fun eq => ne (Fin.ext eq))

end Fold
end TriAPX
