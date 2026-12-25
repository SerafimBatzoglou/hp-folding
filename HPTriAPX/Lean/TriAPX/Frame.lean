module
public import TriAPX.GuardPair

/-! Compute a perimeter cap and an enclosed interval from the word
alone. These bounds hold for every placement of the selected links. -/
@[expose] public section
namespace TriAPX
open Finset

structure Frame (w : Word) (k : ℕ) where
  A : GuardPair w k
  B : GuardPair w k
  order : A.layout B

namespace Frame
variable {w : Word} {k s : ℕ} {f : Fold w} (U V : Frame w k)

def start := U.A.front.lo
def finish := max U.A.rear.hi U.B.rear.hi
def slit := min U.A.rear.lo U.B.rear.lo

def perimeter := (U.B.front.hi-U.start) + (U.finish-U.slit) + 2
def volume := U.slit-U.B.front.hi-1

def payload := univ.filter fun j : Idx w => U.B.front.hi < j.val ∧ j.val < U.slit

structure Captured (P : ContactPair f) : Prop where
  first : U.A.Link f P.a
  second : U.B.Link f P.b
  pages : f.page P.a ≠ f.page P.b

theorem capture (cap : Isolated w) (odd : OddBlocks w) (tail : Tailed w s)
    (small : 22 * deficit f < k) : ∃ P : ContactPair f, U.Captured P := by
  obtain ⟨a,ha⟩ := U.A.force cap odd tail small
  obtain ⟨b,hb⟩ := U.B.force cap odd tail small
  obtain ⟨x,y,z,pg⟩ := U.A.order_pages U.B cap odd tail small U.order ha hb
  exact ⟨⟨a,b,(f.scanned ha.scan).1,(f.scanned hb.scan).1,x,y,z⟩,ha,hb,pg⟩

namespace Captured
variable {U V : Frame w k} {P D : ContactPair f} (h : U.Captured P)
include h

theorem ends :
    U.start ≤ P.a.1.val ∧ P.b.1.val ≤ U.B.front.hi ∧
    U.slit ≤ min P.a.2.val P.b.2.val ∧ P.last.val ≤ U.finish := by
  exact ⟨h.first.first.1,h.second.first.2,min_le_min h.first.second.1 h.second.second.1,
    by rw [ContactPair.last,Fin.val_max]; exact max_le_max h.first.second.2 h.second.second.2⟩

theorem short : P.circuit.len ≤ U.perimeter := by
  have a := h.ends
  rw [ContactPair.last,Fin.val_max] at a
  change P.length ≤ _
  unfold ContactPair.length ContactPair.first ContactPair.second perimeter
  omega

theorem holds : U.payload.image f.pos ⊆ P.circuit.openSites := by
  apply Subset.trans _ (P.open_part h.pages)
  apply image_mono
  intro j hj
  have a := (mem_filter.mp hj).2
  rw [ContactPair.middle,mem_Ioo,Fin.lt_def,Fin.lt_def,Fin.val_min]
  exact ⟨h.ends.2.1.trans_lt a.1,a.2.trans_le h.ends.2.2.1⟩

theorem large : U.volume ≤ P.circuit.openSites.card := by
  apply le_trans _ (P.mass h.pages)
  rw [ContactPair.middle,Fin.card_Ioo,Fin.val_min,volume]
  have := h.ends
  omega

theorem separate (g : V.Captured D) (tail : Tailed w s) (lt : U.finish < V.start) :
    Disjoint P.circuit.disk D.circuit.disk :=
  P.separate D tail (h.ends.2.2.2.trans_lt (lt.trans_le g.ends.1))

end Captured
end Frame
end TriAPX
