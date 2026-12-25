module
public import TriAPX.Disks

/-! Word positions occupied by a guard and its mate. The positions
bound every H in their marker blocks, not just the block starts. -/
@[expose] public section
namespace TriAPX
open Finset

structure Segment where
  lo : ℕ
  hi : ℕ

def Segment.contains (S : Segment) (n : ℕ) := S.lo ≤ n ∧ n ≤ S.hi

def Segment.covers {w : Word} (S : Segment) (T : Finset (Idx w)) : Prop :=
  ∀ j ∈ T, ∀ i ∈ block w j, S.contains i.val

structure GuardPair (w : Word) (k : ℕ) where
  bank : Bank w 8
  mate : Finset (Idx w)
  count : k ≤ bank.sites.card
  reserved : bank.Reserved mate
  front : Segment
  rear : Segment
  initial : front.covers bank.sites
  final : rear.covers mate
  order : front.hi < rear.lo

namespace GuardPair
variable {w : Word} {s k : ℕ} {f : Fold w} (A B : GuardPair w k)

structure Link (f : Fold w) (a : Edge w) : Prop where
  scan : a ∈ f.scan
  first : A.front.contains a.1.val
  second : A.rear.contains a.2.val

theorem force (cap : Isolated w) (odd : OddBlocks w) (tail : Tailed w s)
    (small : 22 * deficit f < k) : ∃ a, A.Link f a := by
  obtain ⟨a,ha,ct,h⟩ := A.bank.guard cap odd tail (small.trans_le A.count) A.reserved
  obtain ⟨u,v,_,gap⟩ := (f.mem_contacts (i := a.1) (j := a.2)).mp ct
  have l : a.1 ∈ block w (root w a.1) := mem_filter.mpr ⟨mem_hs.mpr u,rfl⟩
  have r : a.2 ∈ block w (root w a.2) := mem_filter.mpr ⟨mem_hs.mpr v,rfl⟩
  rcases h with ⟨x,y⟩|⟨x,y⟩
  · exact ⟨a,ha,A.initial _ x _ l,A.final _ y _ r⟩
  have := (A.initial _ x _ r).2
  have := (A.final _ y _ l).1
  have := A.order
  omega

def crosses := A.front.hi < B.front.lo ∧ B.front.hi < A.rear.lo ∧ A.rear.hi < B.rear.lo

theorem interleave (cross : A.crosses B) {a b : Edge w} (ha : A.Link f a) (hb : B.Link f b) :
    Alternates Fin.val a b :=
  ⟨ha.first.2.trans_lt (cross.1.trans_le hb.first.1),
   hb.first.2.trans_lt (cross.2.1.trans_le ha.second.1),
   ha.second.2.trans_lt (cross.2.2.trans_le hb.second.1)⟩

/-- Either direct interleaving, or nested with the three interleavings
witnessed by auxiliary guard pairs. -/
def layout : Prop := A.crosses B ∨
  (A.front.hi < B.front.lo ∧ B.rear.hi < A.rear.lo ∧
    ∃ C D : GuardPair w k, C.crosses A ∧ C.crosses D ∧ D.crosses B)

theorem order_pages (cap : Isolated w) (odd : OddBlocks w) (tail : Tailed w s)
    (small : 22 * deficit f < k) (ord : A.layout B)
    {a b : Edge w} (ha : A.Link f a) (hb : B.Link f b) :
    a.1.val < b.1.val ∧ b.1.val < a.2.val ∧ a.2 ≠ b.2 ∧ f.page a ≠ f.page b := by
  have ac := (f.scanned ha.scan).1
  have bc := (f.scanned hb.scan).1
  rcases ord with alt|⟨first,last,C,D,ca,cd,db⟩
  · have h := A.interleave B alt ha hb
    exact ⟨h.1,h.2.1,fun e => h.2.2.ne (congrArg Fin.val e),f.two_pages tail ac bc h⟩
  obtain ⟨c,hc⟩ := C.force cap odd tail small
  obtain ⟨d,hd⟩ := D.force cap odd tail small
  have endOrder := hb.second.2.trans_lt (last.trans_le ha.second.1)
  have gap := hb.first.2.trans_lt (B.order.trans_le hb.second.1)
  exact ⟨ha.first.2.trans_lt (first.trans_le hb.first.1),gap.trans endOrder,
    fun e => endOrder.ne' (congrArg Fin.val e),
    f.three_links tail ac bc (f.scanned hc.scan).1 (f.scanned hd.scan).1
      (C.interleave A ca hc ha) (C.interleave D cd hc hd) (D.interleave B db hd hb)⟩

end GuardPair
end TriAPX
