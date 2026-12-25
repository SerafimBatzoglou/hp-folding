module

public import HP3D.StripSixMasks

/-! A checked instruction specifies a row, a mask, and either an exact successor row or a common entrance where any next path can be used. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


namespace Detour.Library.Six

open Train

def Accept (r x i : ℕ) := if r<4 then x=r else i=r-4

instance (r x i : ℕ) : Decidable (Accept r x i) := by unfold Accept; infer_instance

def Carry (r : ℕ) (f : Flags) (z : ℤ) :=
  ∃ l : List Call, Good 127 l ∧ (∀ c ∈ l.head?, Accept r c.panel.x c.i) ∧
    (∃ t, f=word l ++ t) ∧ z + 1760*(f.length:ℤ) ≤ 480*(Train.total l:ℤ)

theorem at_inlet (p : Bool) (f : Flags) (z : ℤ) :
    Carry (inlet p) f z ↔ Earn (inlet p) f z := by
  have h : inlet p<4 := by cases p <;> decide
  simp only [Carry,Earn,Accept,ite_eq_left h]

structure Step where
  i : ℕ
  n : ℕ
  mask : ℕ
  x : ℕ
  pay : ℕ
  next : ℕ

namespace Step

def decode (d : ℕ) : Step :=
  ⟨d%1024,d/1024%16,d/16384%8192,d/134217728%4,d/536870912%128,d/68719476736%1024⟩

variable (s : Step)

def face := (entry s.i).panel
def dest := if s.next < 4 then s.next else (entry (s.next-4)).panel.x
def margin := s.pay - s.face.meter
def gain : ℤ := 480*(s.pay:ℤ)-1760*(s.n+1:ℕ)

def legal : Bool :=
  decide (s.face.x=s.x ∧ s.face.meter + s.margin ≤ 127 ∧ s.dest ≤ s.face.y ∧
    ((s.face.y=0 ∧ s.dest=0) ∨ (2 ≤ s.face.y ∧ s.face.y ≤ 3 ∧ 2 ≤ s.dest ∧ s.dest ≤ 3)) ∧
    s.margin ≤ if s.next<4 then 0 else s.face.across (entry (s.next-4)).panel)

def check : Bool := supported s.i s.n s.mask && s.legal

theorem follows {c : Call} (a : Accept s.next c.panel.x c.i) :
    s.dest = c.panel.x ∧
    (if s.next<4 then 0 else s.face.across (entry (s.next-4)).panel) ≤
      s.face.across c.panel := by
  unfold dest
  unfold Accept at a
  split <;> rename_i e
  · rw [ite_eq_left e] at a
    exact ⟨a.symm,Nat.zero_le _⟩
  rw [ite_eq_right e] at a
  simp [Call.panel,a]

theorem prepend (h : s.legal) {r : ℕ} (a : Accept r s.x s.i)
    {f t : Flags} (l : f.length=s.n) (k : available s.i f 0) (b : Bool) {z : ℤ}
    (p : Carry s.next t z) : Carry r (f++b::t) (s.gain+z) := by
  rw [legal,decide_eq_true_eq] at h
  obtain ⟨x,u,d,e,w⟩ := h
  let c : Call := ⟨s.i,f,[b],0,s.margin,k,by simp⟩
  have eq : c.amount=s.face.meter+s.margin := by
    change s.face.meter+0+s.margin=_
    omega
  obtain ⟨v,m,j,⟨y,g⟩,q⟩ := p
  refine ⟨c::v,⟨?_,?_⟩,?_,⟨y,?_⟩,?_⟩
  · exact List.forall_mem_cons.mpr ⟨eq.le.trans u,m.1⟩
  · apply List.isChain_cons.mpr
    refine ⟨?_,m.2⟩
    intro c' k'
    obtain ⟨r1,r2⟩ := s.follows (j c' k')
    rw [r1] at d e
    have allowed : Bend.allowed s.face.y c'.panel.x := by unfold Bend.allowed; omega
    exact ⟨⟨allowed,c.leaves,fun n => False.elim (Nat.not_lt.mpr d n)⟩,
      (w.trans r2).trans (Nat.le_add_right ..)⟩
  · intro c' h'
    have : c=c' := by simpa using h'
    subst c'
    change Accept r s.face.x s.i
    rwa [x]
  · change f++b::t = ((f++[b])++word v)++y
    rw [g]; simp [List.append_assoc]
  change _ ≤ 480*((↑(c.amount+Train.total v):ℤ))
  rw [List.length_append,List.length_cons,l,eq,gain]
  unfold margin
  omega

theorem extend (h : s.check) {r : ℕ} (a : Accept r s.x s.i)
    {f t : Flags} (l : f.length=s.n) (k : fits s.mask f) (b : Bool) {z : ℤ}
    (p : Carry s.next t z) : Carry r (f++b::t) (s.gain+z) := by
  obtain ⟨o,u⟩ := Bool.and_eq_true_iff.mp h
  exact s.prepend u a l (support o l k) b p

end Step

end Detour.Library.Six

end HP3D.Profile.Runs.Strip
