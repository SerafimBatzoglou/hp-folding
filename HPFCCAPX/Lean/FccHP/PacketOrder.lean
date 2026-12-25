module

public import FccHP.Calendar

/-! Access to the block and order theorems from the conclusion of
Fold.packet_channels. All word strands on the actual calendar are
accepted simultaneously in this channel. -/
@[expose] public section
namespace FccHP.Fold
open Alphabet
variable {w : Word} {f : Fold w} {bits R T : ℕ} {pos : 0 < bits}
  {v : Site} {P : ℕ → f.Post (seven bits pos) R T} {i : Idx w}

theorem Channel.calendar_eq (g : f.Channel (seven bits pos) R T v
    (radius bits) (108*bits) P)
    (start : (P 0).tag = calendar bits pos 0) (s : ℕ) (lt : s < 108*bits) :
    calendar bits pos s = (P s).tag := by
  have bound : 2*s < period bits := by unfold period; omega
  obtain ⟨e,p⟩ := g.phase (by rw [start,calendar_zero]) (by rw [start]; rfl) s lt.le bound
  cases h : (P s).tag with
  | mk idx plus =>
    rw [h] at e p
    change idx.val = 2*s at e
    change plus = true at p
    subst plus
    unfold calendar
    congr 1
    apply Fin.ext
    exact (Nat.mod_eq_of_lt bound).trans e.symm

theorem ChannelsAt.packet
    (access : f.ChannelsAt (seven bits pos) R T (radius bits) (108*bits) i)
    (ok : f.Local (seven bits pos) R T (f.pos i) (2*radius bits))
    (big : 10^12*radius bits ≤ R) (align : 100*R ≤ T)
    {arm : Piece w (base bits) (cap bits)}
    (leg : (seven bits pos).Leg i arm (calendar bits pos 0)) :
    ∃ v P, (P 0).i = i ∧ (P 0).b = arm ∧
      f.Packet (seven bits pos) R T v (radius bits) (108*bits) P ∧
      (∀ s, s < 108*bits → calendar bits pos s = (P s).tag) ∧
      ∀ U : ℕ → Idx w → Prop, (seven bits pos).Strand (calendar bits pos) (108*bits) U →
        (seven bits pos).Strand (fun z => (P z).tag) (108*bits) U := by
  obtain ⟨size,_,space,pad⟩ := packet_scale pos big
  obtain ⟨v,P,index,piece,tag,g⟩ := access _ _ leg
  rw [← index] at ok
  have entry := g.entry (ok.shrink (by omega)) ⟨size,align⟩ space
  have e := g.calendar_eq tag
  exact ⟨v,P,index,piece,⟨g,entry,room pos⟩,e,fun _ u => u.relabel e⟩

end FccHP.Fold
