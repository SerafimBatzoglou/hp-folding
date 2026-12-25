module

public import CubicHP.Intervals

/-! Locate the other turn from a single occurrence of 1. The two
    outside gates are 2 unless the interval meets a strand endpoint. -/
@[expose] public section
namespace CubicHP
open Spell

variable {l r a b u v : List ℕ} {B : ℕ}

def EndTwo (l : List ℕ) := l = [] ∨ ∃ x, l = x ++ [2]

def StartTwo (r : List ℕ) := r = [] ∨ ∃ y, r = 2::y

/-- The cut is at the first or second of the two turns. -/
def Cut (a b u l v : List ℕ) :=
  (a = u ++ l ∧ b = l.reverse ++ [1] ++ l ++ v) ∨
  (a = u ++ l ++ [1] ++ l.reverse ∧ b = l ++ v)

structure Around (B : ℕ) (a b u l v : List ℕ) : Prop where
  plain : Plain l
  short : l.length < B
  even : span u % 2 = 0
  start : EndTwo u
  stop : StartTwo v
  cut : Cut a b u l v

theorem Around.full (h : Around B a b u l v) :
    a ++ 1::b = u ++ passes l ++ v := by
  rcases h.cut with ⟨e,d⟩|⟨e,d⟩ <;> simp [e,d,passes]

theorem pass_span (l : List ℕ) : span (passes l) = 3*span l + 22 := by
  simp only [passes,span_append,span_rev,show span [1] = 11 by rfl]
  omega

theorem Around.position (h : Around B a b u l v) :
    span a = span u + span l ∨ span a = span u + 2*span l + 11 := by
  rcases h.cut with ⟨e,_⟩|⟨e,_⟩
  · exact .inl (by rw [e,span_append])
  · right
    rw [e,span_append,span_append,span_append,span_rev,show span [1] = 11 by rfl]
    omega

theorem skip_plain (h : Plain l) (e : a ++ 1::b = l ++ r) :
    ∃ c, a = l++c ∧ r = c++1::b := by
  rcases List.append_eq_append_iff.mp e with ⟨c,rfl,d⟩|yes
  · cases c with
    | nil => exact ⟨[],by simp,by simpa using d.symm⟩
    | cons x c =>
      obtain ⟨rfl,_⟩ := List.cons.inj d
      exact (h.no_one (by simp)).elim
  · exact yes

theorem cut_pass (h : Plain l) (e : a ++ 1::b = passes l ++ v) :
    Cut a b [] l v ∨ ∃ c, a = passes l ++ c ∧ v = c ++ 1::b := by
  simp only [passes,List.append_assoc,List.singleton_append] at e
  obtain ⟨c,rfl,d⟩ := skip_plain h e
  cases c with
  | nil =>
    obtain ⟨_,eq⟩ := List.cons.inj d
    exact .inl (.inl ⟨by simp,by simpa using eq.symm⟩)
  | cons x c =>
    obtain ⟨rfl,d₁⟩ := List.cons.inj d
    obtain ⟨z,rfl,k⟩ := skip_plain h.rev d₁.symm
    cases z with
    | nil =>
      obtain ⟨_,eq⟩ := List.cons.inj k
      exact .inl (.inr ⟨by simp,eq.symm⟩)
    | cons x z =>
      obtain ⟨rfl,k₁⟩ := List.cons.inj k
      obtain ⟨z,rfl,eq⟩ := skip_plain h k₁.symm
      exact .inr ⟨z,by simp [passes],eq⟩

theorem Around.prepend (h : Around B a b u l v) {p : List ℕ} (hp : Plain p) :
    Around B (passes p ++ 2::a) b (passes p ++ 2::u) l v := by
  refine ⟨h.plain,h.short,?_,?_,h.stop,?_⟩
  · rw [span_append,show span (2::u) = 16+span u by rfl]
    have := hp.triple_even
    have := h.even
    omega
  · right
    rcases h.start with rfl|⟨x,rfl⟩
    · exact ⟨passes p,rfl⟩
    · exact ⟨passes p ++ 2::x,by simp⟩
  · rcases h.cut with ⟨e,d⟩|⟨e,d⟩
    · exact .inl ⟨by simp [e],d⟩
    · exact .inr ⟨by simp [e],d⟩

theorem Intervals.turn {ds : List ℕ} (h : Intervals B ds) (e : ds = a ++ 1::b) :
    ∃ u l v, Around B a b u l v := by
  induction h generalizing a with
  | @last l hp sz =>
    have d : a ++ 1::b = passes l ++ [] := by simpa using e.symm
    rcases cut_pass hp d with c|⟨z,_,bad⟩
    · exact ⟨[],l,[],hp,sz,rfl,.inl rfl,.inl rfl,c⟩
    · simp at bad
  | @more l r hp sz _ ih =>
    rcases cut_pass hp e.symm with c|⟨z,rfl,d⟩
    · exact ⟨[],l,2::r,hp,sz,rfl,.inl rfl,.inr ⟨r,rfl⟩,c⟩
    · cases z with
      | nil => simp at d
      | cons x z =>
        obtain ⟨rfl,d₁⟩ := List.cons.inj d
        obtain ⟨u,t,v,p⟩ := ih d₁
        exact ⟨_,t,v,p.prepend hp⟩

end CubicHP
