module

public import FccHP.BitSchedule

/-! Conditional only on the packet and the stated compiler tests,
obtain the two outer witnesses, all bits, every required payment
and the bounds on both reference locations. -/
@[expose] public section
namespace FccHP.Fold
open Seven
variable {w : Word} {f : Fold w} {q k M n R T bits : ℕ} {L : Alphabet q k M}
  {v : Site} {P : ℕ → f.Post L R T} {tag : ℕ → Tag q} {O : Type}
  {a c : Bits bits} {label : O → Outer bits}
  {S : ℕ → Idx w → Prop} {F : O → ℕ → Idx w → Prop}
  {borrow : Tests w bits} {give : O → Tests w bits}

namespace Packet
variable (g : f.Packet L R T v n (108*bits) P)
  (clock : ∀ z, z < 108*bits → tag z = (P z).tag)
  (data : f.Schedule L tag (P 0).i a c label S F borrow give)
include g clock data

theorem supply : Supplied a c label (fun x => f.NextTo v P (108*bits) S (F x))
    (fun z t x => f.Pays L tag borrow (give x) z t) := by
  intro z t need
  obtain ⟨mem,hit,_,o⟩ := data.request z t need
  obtain ⟨D,E,J,K,_,⟨x,offer,eq,dx⟩,adj,exchange⟩ :=
    g.donation clock (cut_inside z t) data.central data.start hit o (data.roles z t need)
  refine ⟨x,⟨cut z t,by have := cut_inside z t; omega,adj.touch mem dx⟩,offer,?_⟩
  simp only [Pays,eq]
  exact exchange

theorem comparison (pos : 0 < bits) :
    ∃ l r, Comparison a c label (fun z t x => f.Pays L tag borrow (give x) z t) l r ∧
      ∀ x, x = l ∨ x = r → ∀ i, F x 0 i →
        f.pos i ∈ box (6*(108*bits)+5) (f.pos (P 0).i) := by
  have central := data.central.relabel clock
  have limit := g.two central data.start (fun x => (data.outer x).relabel clock)
    data.separate data.diff
  obtain ⟨l,r,nl,nr,cmp⟩ := recover_bits pos limit (g.supply clock data)
  refine ⟨l,r,cmp,?_⟩
  intro x e i mem
  have next : f.NextTo v P (108*bits) S (F x) := by
    rcases e with rfl|rfl
    · exact nl
    · exact nr
  exact g.reference ((data.outer x).relabel clock)
    (g.next_visible central data.start next) mem

end Packet
end FccHP.Fold
