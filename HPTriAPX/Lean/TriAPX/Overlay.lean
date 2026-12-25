module
public import TriAPX.PatchClock

/-! Combine two families of paired triples on one clock. Their
occurrences may interleave. Both original lists keep their times. -/
@[expose] public section
namespace TriAPX.Triples
open Finset
variable {α β : Type} {A : Triples (α × Bool)} {B : Triples (β × Bool)}

structure Overlay (A : Triples (α × Bool)) (B : Triples (β × Bool)) : Prop where
  size : A.s = B.s
  gap : ∀ a b, A.pos a+4*A.tag a+9 ≤ B.pos b ∨ B.pos b+4*B.tag b+9 ≤ A.pos a

namespace Overlay
variable (O : A.Overlay B)

def mix : Triples ((α ⊕ β) × Bool) where
  s := A.s
  pos z := Sum.elim (fun a => A.pos (a,z.2)) (fun b => B.pos (b,z.2)) z.1
  tag z := Sum.elim (fun a => A.tag (a,z.2)) (fun b => B.tag (b,z.2)) z.1
  positive := by
    rintro ⟨a|b,t⟩
    · exact A.positive (a,t)
    exact B.positive (b,t)
  stop := by
    rintro ⟨a|b,t⟩
    · exact A.stop (a,t)
    exact (B.stop (b,t)).trans O.size.ge
  apart := by
    rintro ⟨a|b,t⟩ ⟨c|d,u⟩ ne
    · apply A.apart (a,t) (c,u)
      simpa only [ne_eq,Prod.mk.injEq,Sum.inl.injEq] using ne
    · exact O.gap (a,t) (d,u)
    · exact (O.gap (c,u) (b,t)).symm
    apply B.apart (b,t) (d,u)
    simpa only [ne_eq,Prod.mk.injEq,Sum.inr.injEq] using ne

theorem paired (x : A.Paired) (y : B.Paired) : O.mix.Paired := by
  rintro (a|b)
  · exact x a
  exact y b

def first : A.Insert O.mix where
  start := 0
  rev := false
  key a := (.inl a.1,a.2)
  room := (Nat.zero_add _).le
  tag _ := rfl
  place _ := by simp [mix]

def second : B.Insert O.mix where
  start := 0
  rev := false
  key b := (.inr b.1,b.2)
  room := (Nat.zero_add _).le.trans O.size.ge
  tag _ := rfl
  place _ := by simp [mix]

variable [Fintype α] [Fintype β] {P : Route}

def traces (x : A.Traces P univ) (y : B.Traces P univ) : O.mix.Traces P univ where
  length := x.length
  place := Sum.elim x.place y.place
  unique := by
    rintro (a|b) _
    · exact x.unique a (mem_univ _)
    exact y.unique b (mem_univ _)
  step := by
    rintro (a|b) _
    · exact x.step a (mem_univ _)
    exact y.step b (mem_univ _)
  rev := Sum.elim x.rev y.rev
  first := by
    rintro (a|b) _ t
    · exact x.first a (mem_univ _) t
    exact y.first b (mem_univ _) t
  last := by
    rintro (a|b) _ t
    · exact x.last a (mem_univ _) t
    exact (y.last b (mem_univ _) t).trans O.size.ge
  trace := by
    rintro (a|b) _ t
    · exact x.trace a (mem_univ _) t
    exact y.trace b (mem_univ _) t

end Overlay
end TriAPX.Triples
