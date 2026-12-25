module
public import TriAPX.FrontClock

/-! Both ordinary frames still have private labels after further
insertions, provided that the added triples have labels above 64. -/
@[expose] public section
namespace TriAPX

def Triples.Insert.into {α β γ : Type} {D : Triples α} {B : Triples β} {C : Triples γ}
    (I : D.Insert B) (J : B.Insert C) (h : J.rev = false) : D.Insert C where
  start := J.start+I.start
  rev := I.rev
  key a := J.key (I.key a)
  room := by have := I.room; have := J.room; omega
  tag a := (J.tag _).trans (I.tag a)
  place a := by
    rw [J.place,h,ite_eq_right (by decide),I.place]
    omega

namespace Slots.GuardScale
variable {k : ℕ} {α β : Type} (S : GuardScale k) (D : Triples (α × Bool))

theorem select (high : ∀ a, 64 < D.tag a) (b : Bool) :
    ∀ z, base b < (S.joint D).tag z → (S.joint D).tag z ≤ base b + 32 →
    ∃ a, z = ((S.assemble D).insert b).key a := by
  rintro ⟨a|⟨c,r⟩,t⟩ l u
  · have h := high (a,t)
    change D.tag (a,t) ≤ _ at u
    unfold base at u
    split at u <;> omega
  change base b < (S.unit c).frameText.tag (r,t) at l
  change (S.unit c).frameText.tag (r,t) ≤ _ at u
  have h := S.range c (r,t)
  have e : b = c := by
    cases b <;> cases c <;> simp [base] at h l u ⊢ <;> omega
  subst c
  exact ⟨(r,t),rfl⟩

variable {B : Triples β} (high : ∀ a, 64 < D.tag a) (J : (S.joint D).Insert B)
  (fw : J.rev = false) (privateTags : ∀ z, B.tag z ≤ 64 → ∃ a, z = J.key a)

def located (b : Bool) : S.Occurrence B b where
  I := ((S.assemble D).insert b).into J fw
  forward := rfl
  only z l u := by
    have : base b ≤ 32 := by unfold base; split <;> decide
    obtain ⟨a,rfl⟩ := privateTags z (by omega)
    rw [J.tag] at l u
    obtain ⟨x,rfl⟩ := S.select D high b a l u
    exact ⟨x,rfl⟩

variable [Fintype β]

def front : S.Front B where
  one := S.located D high J fw privateTags false
  two := S.located D high J fw privateTags true
  origin := J.lo
  start := by
    simp only [Triples.Insert.lo, located, Triples.Insert.into, Triples.Inlay.insert,
      assemble, start, Bool.false_eq_true, ite_false]
    have := S.lengths
    omega
  lead := by
    simp only [Triples.Insert.lo, located, Triples.Insert.into, Triples.Inlay.insert,
      assemble, start, Bool.false_eq_true, ite_false]
    have := S.lengths
    omega
  ordered := by
    simp only [Triples.Insert.lo, Triples.Insert.hi, located, Triples.Insert.into, Triples.Inlay.insert,
      assemble, start, ite_true, Bool.false_eq_true, ite_false]
    have := S.lengths
    omega
  bridge := by
    simp only [Triples.Insert.lo, Triples.Insert.hi, located, Triples.Insert.into, Triples.Inlay.insert,
      assemble, start, ite_true, Bool.false_eq_true, ite_false]
    have := S.lengths
    omega

end Slots.GuardScale
end TriAPX
