module
public import TriAPX.Inlay

/-! Spell the joint layout once, with one padding run at each end.
Keep the positions, orientation and pair identity of every occurrence. -/
@[expose] public section
namespace TriAPX.Triples.Inlay
variable {α β γ : Type} (L : Inlay α β γ)

def host : Triples (Key α β γ × Bool) where
  s := L.outer.s
  pos := L.pos
  tag := L.tag
  positive := by
    rintro ⟨a|⟨b,c⟩,t⟩
    · exact L.outer.positive (a,t)
    exact (L.part b).positive (c,t)
  stop := by
    rintro ⟨a|⟨b,c⟩,t⟩
    · exact L.outer.stop (a,t)
    have h := L.interval b (c,t)
    have := L.fits b
    change L.pos (inside b (c,t)) + 4*L.tag (inside b (c,t)) + 6 ≤ _
    omega
  apart := by
    rintro ⟨a|⟨b,c⟩,t⟩ ⟨x|⟨y,z⟩,v⟩ ne
    · apply L.outer.apart (a,t) (x,v)
      intro eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact ne rfl
    · exact L.separate (a,t) y (z,v)
    · exact (L.separate (x,v) b (c,t)).symm
    exact L.internal b y (c,t) (z,v) ne

def copy : L.outer.Insert L.host where
  start := 0
  rev := false
  key a := (.inl a.1,a.2)
  room := Nat.zero_add _ |>.le
  tag _ := rfl
  place a := by simp [host,pos]

def insert (b : β) : (L.part b).Insert L.host where
  start := L.start b
  rev := L.rev b
  key := inside b
  room := L.fits b
  tag _ := rfl
  place a := by
    change ((↑(L.start b + ((L.part b).facing (L.rev b)).pos a)) : ℤ) = _
    have := (L.part b).stop a
    unfold facing
    split
    · change ((↑(L.start b + ((L.part b).s-((L.part b).pos a+4*(L.part b).tag a+6)))) : ℤ) = _
      omega
    omega

theorem paired (out : L.outer.Paired) (inner : ∀ b, (L.part b).Paired) :
    L.host.Paired := by
  rintro (a|⟨b,c⟩)
  · exact out a
  exact inner b c

theorem count [Fintype α] [Fintype β] [Fintype γ] :
    Fintype.card (Key α β γ × Bool) =
      2*Fintype.card α + 2*Fintype.card β*Fintype.card γ := by
  rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_sum,Fintype.card_prod]
  ring

theorem even [Fintype α] [Fintype β] [Fintype γ] : Even (Fintype.card (Key α β γ × Bool)) := by
  rw [Fintype.card_prod,Fintype.card_bool]
  exact ⟨_,mul_two _⟩

end TriAPX.Triples.Inlay
