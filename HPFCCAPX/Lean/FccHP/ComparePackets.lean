module

public import FccHP.NoReuse

/-! The complete geometric comparison outside the established
exceptional sets. Schedule and the word seed bounds still have to
be discharged for the compiler. -/
@[expose] public section
namespace FccHP.Fold
open Seven Alphabet
variable {w : Word} {f : Fold w} {bits R T : ℕ} {pos : 0 < bits} {i : Idx w}

def Compares (f : Fold w) (bits : ℕ) (pos : 0 < bits) (i : Idx w) :=
  ∀ arm : Piece w (base bits) (cap bits), (seven bits pos).Leg i arm (calendar bits pos 0) →
  ∀ {O : Type} {a c : Bits bits} {label : O → Outer bits}
    {S : ℕ → Idx w → Prop} {F : O → ℕ → Idx w → Prop}
    {borrow : Tests w bits} {give : O → Tests w bits},
    f.Schedule (seven bits pos) (calendar bits pos) i a c label S F borrow give →
    ∃ l r, Comparison a c label
      (fun z t x => f.Pays (seven bits pos) (calendar bits pos) borrow (give x) z t) l r ∧
      ∀ x, x = l ∨ x = r → ∀ j, F x 0 j → f.pos j ∈ box (radius bits) (f.pos i)

theorem ChannelsAt.compares
    (access : f.ChannelsAt (seven bits pos) R T (radius bits) (108*bits) i)
    (ok : f.Local (seven bits pos) R T (f.pos i) (2*radius bits))
    (big : 10^12*radius bits ≤ R) (align : 100*R ≤ T) : f.Compares bits pos i := by
  intro arm leg O a c label S F borrow give data
  obtain ⟨v,P,origin,_,packet,clock,_⟩ := access.packet ok big align leg
  rw [← origin] at data ⊢
  obtain ⟨l,r,cmp,close⟩ := packet.comparison clock data pos
  exact ⟨l,r,cmp,fun x e j mem => box_mono (close _ e _ mem) (by have := packet.room; omega)⟩

theorem compare_packets (f : Fold w) (b R T : ℕ) (positive : 0 < b)
    (big : 10^12*radius b ≤ R) (align : 100*R ≤ T) :
    ∃ E F G : Finset (Idx w),
      E.card * (T+1) ≤
        (f.deficit + (pieceSeeds w (base b) (cap b)).card) * (2*R+200*T+211)^3 * (T+1) +
        288 * ((hs w).card * (24*R+13)) * (2*R+1)^3 ∧
      F.card * (2*(R/1000)+1) ≤ (hs w).card * 12 * tipCost (cap b) ∧
      G.card ≤ (E.card + F.card + (programSeeds w (seven b positive)).card) * (4*radius b+1)^3 ∧
      ∀ i : Idx w, i ∉ G → Center i → f.Compares b positive i := by
  obtain ⟨E,F,G,c1,c2,c3,h⟩ := f.packet_channels b R T positive big align
  refine ⟨E,F,G,c1,c2,c3,?_⟩
  intro j out mid
  obtain ⟨ok,good⟩ := h _ out
  exact (good mid).2.compares ok big align

end FccHP.Fold
