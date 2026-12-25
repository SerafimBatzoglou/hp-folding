module

public import FccHP.Closing

/-! Actual reciprocal lookup in the fold. The tag and six word
indices suffice to compare results obtained in unrelated frames. -/
@[expose] public section
namespace FccHP.Fold
variable {w : Word} {f : Fold w} {q k M n R T h : ℕ} {L : Alphabet q k M}
  {x y X Y v d p z : Site} {a b : Tag q} {i j t : ℤ}
  {A B C D E I J : Idx w} {l r m : ℕ}
  {U V W : ℕ → Idx w} {P : ℕ → f.Post L R T} {s : ℕ}

structure Exchange (f : Fold w) (L : Alphabet q k M) (a b : Tag q)
    (A B C D E J : Idx w) : Prop where
  fromOpening : f.TurnProbe L b A B C D E
  fromClosing : f.TurnProbe L a J E D C B

theorem Exchange.donor {D' E' J' : Idx w} {a' : Tag q}
    (p : f.Exchange L a b A B C D E J) (r : f.Exchange L a' b A B C D' E' J') :
    D = D' ∧ E = E' := p.fromOpening.unique r.fromOpening

theorem Exchange.borrower {A' B' C' : Idx w} {b' : Tag q}
    (p : f.Exchange L a b A B C D E J) (r : f.Exchange L a b' A' B' C' D E J) :
    B = B' ∧ C = C' := (p.fromClosing.unique r.fromClosing).symm

def Beside (f : Fold w) (v : Site) (P : ℕ → f.Post L R T) (s : ℕ) (I D : Idx w) :=
  ∃ i t : ℤ, (t = 1 ∨ t = -1) ∧ f.pos I = onRow (f.pos (P s).i) v i ∧
    f.pos D = onRow (f.pos (P s).i) v (i+t)

theorem Beside.touch {S T' : ℕ → Idx w → Prop}
    (p : f.Beside v P s I D) (one : S s I) (two : T' s D) :
    f.Touch v P S T' s ∨ f.Touch v P T' S s := by
  obtain ⟨i,t,sign,x,y⟩ := p
  rcases sign with rfl|rfl
  · exact .inl ⟨i,⟨_,one,x⟩,⟨_,two,y⟩⟩
  · refine .inr ⟨i+ -1,⟨_,two,y⟩,_,one,?_⟩
    rw [show i+ -1+1 = i by omega]; exact x

theorem Packet.exchange {K : Idx w} (g : f.Packet L R T v n h P) (lt : s+1 < h)
    (o : L.Opening (fun z => (P z).tag) h s I A B C)
    (u : f.AcrossOpening L v P n h s I A B C D E i j t)
    (diff : J ≠ I) (roles : L.Closing (fun z => (P z).tag) s D E J K ∨
      L.Closing (fun z => (P z).tag) s E D J K) :
    L.Closing (fun z => (P z).tag) s D E J K ∧ f.Beside v P s I D ∧
      f.Exchange L (P s).tag (P (s+1)).tag.flip A B C D E J := by
  have size := g.room
  have lo : s < h := by omega
  obtain ⟨c,seat⟩ := g.donor_side lo u diff roles
  have bound := u.base.bound
  have sign := u.sign
  unfold Small at bound
  have rev := g.path.reverse_probe lo sign (u.base.enlarge (by omega)) u.start u.near u.far
    (u.one.enlarge (by omega)) (u.two.enlarge (by omega)) seat o.2.1 c.turn c.2.1 c.1 (by omega)
  exact ⟨c,⟨i,t,sign,u.base.site,u.one.site⟩,u.probe,rev⟩

end FccHP.Fold
