module

public import FccHP.PacketTests

/-! A record of a packet in an arbitrary guarded substring.
The witnesses are word indices, without reference to any fold. -/
@[expose] public section
namespace FccHP.Seven
open Alphabet
variable {bits : ℕ} {pos : 0 < bits} {w : Word} {l m r s t o e a b c d i j : ℕ}
  {A B C : ℕ → Idx w} {x y : Idx w} {xs ys : List (Tag (period bits))}
variable {role : Role} {low high : Idx w → Prop}

structure Record (pos : 0 < bits) (w : Word) (act : Actions bits) (o e : ℕ)
    (u : Tests w bits) : Prop where
  scan : Scan pos w 0 (108*bits) o e
  tests : ∀ z t, TestData pos (cut z t) (act z t)
    (Row pos w o e (cut z t)) (Row pos w o e (cut z t+1)) (u z t)

theorem read_packet (act : Actions bits)
    (h : Enclosed w o ((seven bits pos).strand (packet pos act))) :
    ∃ u : Tests w bits, Record pos w act o (o+((seven bits pos).strand (packet pos act)).length) u := by
  have ev := fun z t => packet_cut act z t h
  exact ⟨fun z t => Classical.choose (ev z t),decode_packet act h,
    fun z t => Classical.choose_spec (ev z t)⟩

namespace Record
variable {act : Actions bits} {u : Tests w bits} (p : Record pos w act o e u)
include p

theorem reference :
    ∃ i : Idx w, Row pos w o e 0 i ∧
      ∃ arm : Piece w (base bits) (cap bits),
        (seven bits pos).Leg i arm (calendar bits pos 0) ∧ o ≤ i.val ∧ i.val < e := by
  obtain ⟨i,h,_⟩ := p.scan.start
  obtain ⟨b,leg⟩ := h.2.2.2
  exact ⟨i,h,b,leg,h.1,h.2.1⟩

theorem strand : (seven bits pos).Strand (calendar bits pos) (108*bits) (Row pos w o e) :=
  p.scan.strand

theorem distinct {act' : Actions bits} {u' : Tests w bits}
    (_other : Record pos w act' a b u') (disjoint : e ≤ a ∨ b ≤ o) :
    Fold.Apart (108*bits) (Row pos w o e) (Row pos w a b) := by
  intro s _ x mem mem'
  have := p.scan.width
  obtain ⟨_,_,_⟩ := mem
  obtain ⟨_,_,_⟩ := mem'
  omega

end Record
end FccHP.Seven
