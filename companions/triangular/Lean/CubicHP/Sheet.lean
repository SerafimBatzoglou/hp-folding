module

public import CubicHP.Layout

/-! A complete supply interval in both index systems. Each preceding
    interval of L levels costs exactly 3L expanded gates including its exit. -/
@[expose] public section
namespace CubicHP
open Spell

structure Sheet (B : ℕ) (gs : List Gate) (ds : List ℕ) where
  before : List Gate
  u : List ℕ
  l : List ℕ
  rest : List Gate
  v : List ℕ
  logical : gs = before ++ inactive l ++ rest
  full : ds = u ++ passes l ++ v
  count : u.length = 3*before.length
  plain : Plain l
  short : l.length < B
  even : span u % 2 = 0
  start : EndTwo u
  resume : (rest = [] ∧ v = []) ∨
    ∃ t r, rest = trigger::t ∧ v = 2::r ∧ Layout B t r

variable {gs : List Gate} {ds : List ℕ} {B i : ℕ}

theorem inactive_length (l : List ℕ) : (inactive l).length = l.length :=
  List.length_map _

namespace Sheet
variable (s : Sheet B gs ds)

def prepend (a : List ℕ) (p : Plain a) :
    Sheet B (inactive a ++ trigger::gs) (passes a ++ 2::ds) where
  before := inactive a ++ trigger::s.before
  u := passes a ++ 2::s.u
  l := s.l
  rest := s.rest
  v := s.v
  logical := by simp [s.logical]
  full := by simp [s.full]
  count := by simp only [List.length_append,List.length_cons,passes_length,inactive_length,s.count]; omega
  plain := s.plain
  short := s.short
  even := by
    rw [span_append,show span (2::s.u) = 16+span s.u by rfl]
    have := p.triple_even
    have := s.even
    omega
  start := by
    right
    rcases s.start with e|⟨x,e⟩
    · exact ⟨passes a,by rw [e]⟩
    · exact ⟨passes a ++ 2::x,by simp [e]⟩
  resume := s.resume

theorem stop : StartTwo s.v := by
  rcases s.resume with h|⟨_,r,_,e,_⟩
  · exact .inl h.2
  · exact .inr ⟨r,e⟩

theorem length : ds.length = s.u.length + (3*s.l.length+2) + s.v.length := by
  simpa only [List.length_append,passes_length] using congrArg List.length s.full

end Sheet

theorem Layout.locate (h : Layout B gs ds) (hi : i ≤ gs.length) :
    ∃ s : Sheet B gs ds, ∃ a : ℕ, a ≤ s.l.length ∧ i = s.before.length + a := by
  induction h generalizing i with
  | @last l p sz =>
    rw [inactive_length] at hi
    exact ⟨⟨[],[],l,[],[],by simp,by simp,rfl,p,sz,rfl,.inl rfl,.inl ⟨rfl,rfl⟩⟩,i,hi,
      (zero_add _).symm⟩
  | @more l r t p sz tail ih =>
    by_cases le : i ≤ l.length
    · exact ⟨⟨[],[],l,trigger::t,2::r,by simp,by simp,rfl,p,sz,rfl,.inl rfl,
        .inr ⟨_,_,rfl,rfl,tail⟩⟩,i,le,(zero_add _).symm⟩
    rw [List.length_append,inactive_length,List.length_cons] at hi
    obtain ⟨s,a,ha,e⟩ := ih (i := i-l.length-1) (by omega)
    exact ⟨s.prepend l p,a,ha,by
      simp only [Sheet.prepend,List.length_append,List.length_cons,inactive_length]
      omega⟩

structure Row (B : ℕ) (gs : List Gate) (ds : List ℕ) where
  s : Sheet B gs ds
  a : ℕ
  le : a ≤ s.l.length

theorem Layout.row (h : Layout B gs ds) (hi : i ≤ gs.length) :
    ∃ z : Row B gs ds, i = z.s.before.length + z.a := by
  obtain ⟨s,a,ha,e⟩ := h.locate hi
  exact ⟨⟨s,a,ha⟩,e⟩

namespace Row
variable (z : Row B gs ds)

def level := z.s.before.length + z.a
def first := z.s.u.length + z.a
def back := z.s.u.length + 2*z.s.l.length + 1 - z.a
def third := z.s.u.length + 2*(z.s.l.length+1) + z.a

theorem order : z.first < z.back ∧ z.back < z.third ∧ z.third ≤ ds.length := by
  unfold first back third
  have := z.le
  have := z.s.length
  omega

theorem bounds : 3*z.level ≤ z.first + 2*B ∧ z.third ≤ 3*z.level + 2*B := by
  unfold first third level
  have := z.s.short
  have := z.s.count
  have := z.le
  omega

theorem back_visit : Visit B ds z.back z.s.u z.s.l z.s.v := by
  have := z.le
  refine ⟨z.s.full,z.s.plain,z.s.short,z.s.even,z.s.start,z.s.stop,?_,?_⟩
  · unfold back; omega
  · rw [passes_length]; unfold back; omega

theorem is_return : ReturnAt B ⟨false,ds⟩ z.back := by
  refine ⟨_,_,_,z.back_visit,?_⟩
  have := z.le
  unfold back
  omega

end Row
end CubicHP
