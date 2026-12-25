module

public import FccHP.LocalRole

/-! A center opening at cut 1 forces an adjacent donor and
mutually unique pair lookups. The compiler must supply DonorsAt
and the schedule of the central strand. -/
@[expose] public section
namespace FccHP.Fold
variable {w : Word} {f : Fold w} {q k M n R T h : ℕ} {L : Alphabet q k M}
  {x y X Y v d p z : Site} {a b : Tag q} {i j t : ℤ}
  {A B C D E I J : Idx w} {l r m : ℕ}
  {U V W : ℕ → Idx w} {P : ℕ → f.Post L R T} {s : ℕ}

theorem Packet.donation (g : f.Packet L R T v n h P) {tag : ℕ → Tag q}
    (clock : ∀ z, z < h → tag z = (P z).tag) (lt : s+1 < h)
    {S : ℕ → Idx w → Prop} (strand : L.Strand tag h S) (start : S 0 (P 0).i)
    (mem : S (s+1) A) (o : L.Opening tag h s I A B C)
    {Q : Idx w → Idx w → Idx w → Idx w → Prop}
    (roles : f.DonorsAt L tag h s (P 0).i I Q) :
    ∃ D E J K, L.Closing tag s D E J K ∧ Q D E J K ∧
      f.Beside v P s I D ∧ f.Exchange L (tag s) (tag (s+1)).flip A B C D E J := by
  have room := g.room
  have lo : s < h := by omega
  have hit : f.Hits v P S 0 0 :=
    ⟨0,by unfold Small; omega,_,start,by rw [onRow,zero_zsmul,add_zero]⟩
  obtain ⟨_,seat⟩ := (g.path.track g.entry (strand.relabel clock) (by omega)
    (by omega) hit _ lt).covers _ mem
  have op := o.relabel lt clock
  obtain ⟨D,E,i,t,u⟩ := g.opening lt op (seat.enlarge (by omega))
  obtain ⟨md,me,pair⟩ := u.probe.pair op.2.1 op.1
  change L.Connects D (P s).tag E (P s).tag at pair
  rw [← clock s lo] at pair
  obtain ⟨J,K,diff,c⟩ := roles _ _ md me pair (g.path.seat_near lo u.one)
    (g.path.seat_near lo u.two)
  rcases c with ⟨close,data⟩|⟨back,_⟩
  · obtain ⟨_,adj,e⟩ := g.exchange lt op u diff (.inl (close.relabel lt clock))
    rw [← clock s lo,← clock (s+1) lt] at e
    exact ⟨_,_,_,_,close,data,adj,e⟩
  · have y := g.closing lo (back.relabel lt clock) u.two u.one
    have := y.ne u.base diff
    omega

end FccHP.Fold
