module

public import HP3D.Trio

/-! The flags over an arbitrary finite black set. Count each ordered
triangle, thereby retaining both orientations of each of its lines. -/
@[expose] public section
namespace HP3D.Upper
open FccHP Finset

abbrev Flag := Site × Trio
abbrev Property := Trio → Finset Site → Prop

def white (B : Finset Site) (x : Site) := dirs.filter fun d => x+d ∉ B

def flags (B : Finset Site) (P : Property) [∀ t s, Decidable (P t s)] :=
  (B ×ˢ bearings).filter fun a => P a.2 (white B a.1)

theorem mem_flags {B : Finset Site} {P : Property} [∀ t s, Decidable (P t s)] {a : Flag} :
    a ∈ flags B P ↔ a.1 ∈ B ∧ a.2 ∈ bearings ∧ P a.2 (white B a.1) := by
  simp [flags,and_assoc]

def occurs (P : Property) [∀ t s, Decidable (P t s)] (o : Finset Site) :=
  (bearings.filter fun t => P t o).card

theorem flags_card (B : Finset Site) (P : Property) [∀ t s, Decidable (P t s)] :
    (flags B P).card = ∑ x ∈ B, occurs P (white B x) := by
  simp only [flags,occurs,card_filter,Finset.sum_product]

def advance (a : Flag) : Flag := (a.1+a.2.step,a.2)

theorem advance_inj : Function.Injective advance := by
  rintro ⟨x,t⟩ ⟨y,u⟩ h
  simp [advance] at h
  obtain ⟨e,rfl⟩ := h
  simp_all

theorem reverse_count (B : Finset Site) :
    (flags B (fun t o => o = crown t.p)).card =
      (flags B (fun t o => o = crown t.q)).card := by
  refine card_bij' (fun a _ => (a.1,a.2.flip)) (fun a _ => (a.1,a.2.flip)) ?_ ?_ ?_ ?_
  · intro a h
    obtain ⟨l,r,e⟩ := mem_flags.mp h
    exact mem_flags.mpr ⟨l,(Trio.correct _ r).reverse,e⟩
  · intro a h
    obtain ⟨l,r,e⟩ := mem_flags.mp h
    exact mem_flags.mpr ⟨l,(Trio.correct _ r).reverse,e⟩
  · intro _ _; rfl
  intro _ _; rfl

def planes (B : Finset Site) : Lines Flag where
  all := flags B Trio.keeps
  move := advance
  inj := advance_inj
  start := flags B fun t o => o = crown t.p
  finish := flags B fun t o => o = crown t.q
  equal := reverse_count B
  starts := by
    intro a h
    obtain ⟨l,r,e⟩ := mem_flags.mp h
    exact mem_flags.mpr ⟨l,r,.inr (.inl e)⟩
  ends := by
    intro a h
    obtain ⟨l,r,e⟩ := mem_flags.mp h
    exact mem_flags.mpr ⟨l,r,.inr (.inr (.inl e))⟩
  no_in := by
    rintro ⟨x,t⟩ p q
    have h : x ∈ B := (mem_flags.mp p).1
    have e : white B (x+t.step) = crown t.p := (mem_flags.mp q).2.2
    have m := (Trio.correct t (mem_flags.mp p).2.1).past
    rw [← e,white,mem_filter] at m
    apply m.2
    rwa [Trio.step,add_assoc,sub_add_sub_cancel,sub_self,add_zero]
  no_out := by
    rintro ⟨x,t⟩ p q
    have h : x+t.step ∈ B := (mem_flags.mp q).1
    have e : white B x = crown t.q := (mem_flags.mp p).2.2
    have m := (Trio.correct t (mem_flags.mp p).2.1).future
    rw [← e,white,mem_filter] at m
    exact m.2 h

theorem white_next {B : Finset Site} {x d : Site} (dir : d ∈ dirs)
    (m : d ∉ white B x) : x+d ∈ B := by
  by_contra h
  exact m (mem_filter.mpr ⟨dir,h⟩)

theorem compatible {B : Finset Site} {x d : Site} (h : x ∈ B) (m : d ∉ white B x) :
    Trio.incoming (white B (x+d)) d (white B x) := by
  refine ⟨fun p => (mem_filter.mp p).2 (by simpa),m,fun u a b => ?_⟩
  simp [white,a,b,add_assoc]

theorem end_count (B : Finset Site) : (planes B).last.card ≤ (flags B Trio.endAt).card := by
  apply Finset.card_le_card_of_injOn advance _ advance_inj.injOn
  rintro ⟨x,t⟩ h
  obtain ⟨p,q⟩ := mem_sdiff.mp h
  obtain ⟨u,g⟩ := mem_filter.mp p
  obtain ⟨l,r,e⟩ := mem_flags.mp (show (x,t) ∈ flags B Trio.keeps from u)
  have k := Trio.correct t r
  have ne : white B x ≠ crown t.q := fun a => q (mem_flags.mpr ⟨l,r,a⟩)
  change t.keeps (white B x) at e
  have m : t.step ∉ white B x := by
    rcases e with a|a|a|a <;> rw [a]
    · exact k.other.1
    · exact k.other.2.1
    · contradiction
    exact k.other.2.2
  have y := white_next k.dir m
  have inc := compatible (B := B) (x := x) l m
  refine mem_flags.mpr ⟨y,r,fun a => g (mem_flags.mpr ⟨y,r,a⟩),?_⟩
  rcases e with a|a|a|a <;> rw [a] at inc
  · exact .inl inc
  · exact .inr (.inl inc)
  · exact .inr (.inr (.inl inc))
  exact .inr (.inr (.inr inc))

end HP3D.Upper
