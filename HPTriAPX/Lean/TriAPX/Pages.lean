module
public import TriAPX.Tails

/-! A single simultaneous page assignment to every scoring contact,
and hence to the deterministic marker matching. -/
@[expose] public section
namespace TriAPX
open Finset
variable {w : Word} {s : ℕ}

/-- All H positions are in a short core between two long tails. -/
structure Tailed (w : Word) (s : ℕ) : Prop where
  width : ∀ i ∈ hs w, ∀ j ∈ hs w, j.val-i.val ≤ s
  left : ∀ i ∈ hs w, (2*s+1)^2 < i.val
  right : ∀ i ∈ hs w, (2*s+1)^2 < w.length-1-i.val

def Alternates {α : Type} (tag : α → ℕ) (a b : α × α) : Prop :=
  tag a.1 < tag b.1 ∧ tag b.1 < tag a.2 ∧ tag a.2 < tag b.2

def origin (w : Word) (i : Idx w) : ℕ := (root w i).val

namespace Fold
variable (f : Fold w) {a b : Edge w}

def loop (a : Edge w) (h : a ∈ f.contacts) : Arc f where
  lo := a.1
  hi := a.2
  gap := ((f.mem_contacts (i := a.1) (j := a.2)).mp h).2.2.2
  close := ((f.mem_contacts (i := a.1) (j := a.2)).mp h).2.2.1

def page (a : Edge w) : Bool := if h : a ∈ f.contacts then (f.loop a h).page else false

theorem two_pages (tail : Tailed w s) (ha : a ∈ f.contacts) (hb : b ∈ f.contacts)
    (alt : Alternates Fin.val a b) : f.page a ≠ f.page b := by
  obtain ⟨u,v,_⟩ := (f.mem_contacts (i := a.1) (j := a.2)).mp ha
  obtain ⟨x,y,_⟩ := (f.mem_contacts (i := b.1) (j := b.2)).mp hb
  rw [page,dite_eq_left ha,page,dite_eq_left hb]
  exact Arc.opposite _ _ alt
    (tail.width _ (mem_hs.mpr u) _ (mem_hs.mpr v))
    (tail.width _ (mem_hs.mpr x) _ (mem_hs.mpr y))
    (tail.right _ (mem_hs.mpr v)) (tail.left _ (mem_hs.mpr x))

theorem marker_pages (cap : Isolated w) (tail : Tailed w s)
    (ha : a ∈ f.scan) (hb : b ∈ f.scan) (alt : Alternates (origin w) a b) :
    f.page a ≠ f.page b := by
  have c := (f.scanned ha).1
  have d := (f.scanned hb).1
  obtain ⟨u,v,_⟩ := (f.mem_contacts (i := a.1) (j := a.2)).mp c
  obtain ⟨x,y,_⟩ := (f.mem_contacts (i := b.1) (j := b.2)).mp d
  exact f.two_pages tail c d
    ⟨index_order cap (mem_hs.mpr u) (mem_hs.mpr x) alt.1,
     index_order cap (mem_hs.mpr x) (mem_hs.mpr v) alt.2.1,
     index_order cap (mem_hs.mpr v) (mem_hs.mpr y) alt.2.2⟩

end Fold
end TriAPX
