module

public import FccHP.Channel

/-! Access to a long channel is paid for once, by the same three
exceptional sets. The start arm may be chosen by a word index and
a signed label, independently of the fold. -/
@[expose] public section
namespace FccHP.Fold
variable {w : Word} {f : Fold w} {q k M n R T h : ℕ} {L : Alphabet q k M}
  {i : Idx w}

def ChannelsAt (f : Fold w) (L : Alphabet q k M) (R T n h : ℕ) (i : Idx w) :=
  ∀ b : Piece w k M, ∀ a : Tag q, L.Leg i b a →
    ∃ v P, (P 0).i = i ∧ (P 0).b = b ∧ (P 0).tag = a ∧ f.Channel L R T v n h P

theorem Local.channels (g : f.Local L R T (f.pos i) (n+20*M+3*M*h))
    (scale : Scale R T M) (space : n+7*M+6 ≤ R/4) (mid : Center i) :
    f.ChannelsAt L R T n h i := by
  intro b a leg
  have state := g _ mid (box_refl _ _)
  obtain ⟨D⟩ := state.docks b leg.attached
  let A : f.Post L R T := ⟨i,b,a,leg,D,state.clock⟩
  obtain ⟨P,start,path⟩ := A.channel scale (v := D.v) (.inl rfl) g space
  exact ⟨D.v,P,by rw [start],by rw [start],by rw [start],path⟩

theorem channels (f : Fold w) (L : Alphabet q k M) (R T n h : ℕ)
    (large : 10^8*M ≤ R) (align : 100*R ≤ T) (space : n+7*M+6 ≤ R/4) :
    ∃ E F G : Finset (Idx w),
      E.card * (T+1) ≤
        (f.deficit + (pieceSeeds w k M).card) * (2*R+200*T+211)^3 * (T+1) +
        288 * ((hs w).card * (24*R+13)) * (2*R+1)^3 ∧
      F.card * (2*(R/1000)+1) ≤ (hs w).card * 12 * tipCost M ∧
      G.card ≤ (E.card + F.card + (programSeeds w L).card) * (2*(n+20*M+3*M*h)+1)^3 ∧
      ∀ i : Idx w, i ∉ G → f.Local L R T (f.pos i) (n+20*M+3*M*h) ∧
        (Center i → f.Synchronized L R T i ∧ f.ChannelsAt L R T n h i) := by
  obtain ⟨E,F,G,c1,c2,c3,hg⟩ := f.sync L R T (n+20*M+3*M*h) large align (by omega)
  refine ⟨E,F,G,c1,c2,c3,?_⟩
  intro j out
  obtain ⟨ok,sync'⟩ := hg j out
  exact ⟨ok,fun mid => ⟨sync' mid,ok.channels ⟨large,align⟩ space mid⟩⟩

end FccHP.Fold
