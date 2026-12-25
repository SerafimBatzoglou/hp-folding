module

public import CubicHP.IntervalReset

/-! The three expansions which can combine two positive offers. For
3071 and 303* the compressed rule takes the low credit on both rows. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval
open Bands

variable {s : Stream} {a b c : ℕ} {l h : Bool}

theorem plain_seven (q : b ∈ [7,17]) : Can l h [b] (weightOf .u35 l h) := by
  have e : ∀ l h, (120,weightOf .u35 l h) ∈ book l h := by decide +kernel
  refine Can.one (.fixed (e l h) (by decide +kernel) ?_)
  change Match [393664] [b]
  refine .cons (.inr ?_) .nil
  simp at q
  rcases q with rfl|rfl <;> decide

theorem bend_seven (a : ℕ) (q : b ∈ [7,17]) : Can l h [a,b,1] (weightOf .u50 l h) := by
  have e : ∀ l h, (126,weightOf .u50 l h) ∈ book l h := by decide +kernel
  refine Can.one (.fixed (e l h) (by decide +kernel) ?_)
  change Match [star,131200,star] [a,b,1]
  refine .cons (.inl rfl) (.cons (.inr ?_) (.cons (.inl rfl) .nil))
  simp at q
  rcases q with rfl|rfl <;> decide

theorem pad_three (b : ℕ) (p : a ∈ [3,13]) : Can l h [a,b] (weightOf .plain15 l h) := by
  have e : ∀ l h, (121,weightOf .plain15 l h) ∈ book l h := by decide +kernel
  refine Can.one (.fixed (e l h) (by decide +kernel) ?_)
  change Match [8200,star] [a,b]
  refine .cons (.inr ?_) (.cons (.inl rfl) .nil)
  simp at p
  rcases p with rfl|rfl <;> decide

theorem exchange_three (a c : ℕ) (q : b ∈ [3,13]) : Can l h [a,b,c] (weightOf .u35 l h) := by
  have e : ∀ l h, (100,weightOf .u35 l h) ∈ book l h := by decide +kernel
  refine Can.one (.fixed (e l h) (by decide +kernel) ?_)
  change Match [star,8200,star] [a,b,c]
  refine .cons (.inl rfl) (.cons (.inr ?_) (.cons (.inl rfl) .nil))
  simp at q
  rcases q with rfl|rfl <;> decide

theorem seven_five (p : Opened [32800,513,131200,2] s) :
    Can l h s (weightOf .u70 l h) := by
  obtain ⟨a,t,rfl,g,e⟩ := p.letter [5,15] (by decide)
  obtain ⟨xs,v,rfl,ne,z,m⟩ := e.empties
  obtain ⟨b,f,rfl,q,n⟩ := m.letter [7,17] (by decide)
  rw [n.end1]
  obtain ⟨u,d,rfl⟩ := peel ne
  have a' : a ∈ [4,5,8,15,18] := by simp at g ⊢; grind
  have hh := z d (by simp)
  rcases hh with rfl|rfl
  · have y := leading (l := l) (h := h) u a' (b := 0) (.inl rfl)
    have r := (plain_seven (l := l) (h := h) q).right [1]
    apply Can.lower (n := weightOf .u35 l h + weightOf .u35 l h)
    · exact y.add r
    cases l <;> cases h <;> decide
  rw [List.append_assoc]
  exact (Can.one (.padSeven q)).left (a::u)

theorem seven_three (p : Opened [8200,513,131200,2] s) :
    Can l h s (weightOf .u65 l false) := by
  obtain ⟨a,t,rfl,g,e⟩ := p.letter [3,13] (by decide)
  obtain ⟨xs,v,rfl,ne,z,m⟩ := e.empties
  obtain ⟨b,f,rfl,q,n⟩ := m.letter [7,17] (by decide)
  rw [n.end1]
  obtain ⟨d,u,rfl⟩ := List.exists_cons_of_ne_nil ne
  by_cases single : u = []
  · subst u
    apply Can.lower (n := weightOf .u70 l h)
    · rcases z d List.mem_cons_self with rfl|rfl
      · exact (Can.one (.pad g (.inl rfl))).right [b,1]
      exact (Can.one (.padSeven q)).left [a]
    cases l <;> cases h <;> decide
  obtain ⟨v,r,rfl⟩ := peel single
  apply Can.lower (n := weightOf .plain15 l h + weightOf .u50 l h)
  · rw [List.cons_append,List.append_assoc]
    exact (pad_three d g).add ((bend_seven r q).left v)
  cases l <;> cases h <;> decide

theorem spaced_three (p : Opened [8200,513,8200,star] s) :
    Can l h s (weightOf .u50 l false) := by
  obtain ⟨a,t,rfl,g,e⟩ := p.letter [3,13] (by decide)
  obtain ⟨xs,v,rfl,ne,z,m⟩ := e.empties
  obtain ⟨b,f,rfl,q,n⟩ := m.letter [3,13] (by decide)
  obtain ⟨c,cs,rfl⟩ := List.exists_cons_of_ne_nil n.nonempty
  obtain ⟨d,u,rfl⟩ := List.exists_cons_of_ne_nil ne
  by_cases single : u = []
  · subst u
    rcases z d List.mem_cons_self with rfl|rfl
    · apply Can.lower (n := weightOf .u70 l h)
      · exact (Can.one (.pad g (.inl rfl))).right (b::c::cs)
      cases l <;> cases h <;> decide
    apply Can.lower (n := weightOf .u50 l h)
    · exact (Can.one (.spaced c g q)).right cs
    cases l <;> cases h <;> decide
  obtain ⟨v,r,rfl⟩ := peel single
  apply Can.lower (n := weightOf .plain15 l h + weightOf .u35 l h)
  · rw [List.cons_append,List.append_assoc]
    exact (pad_three d g).add (((exchange_three r c q).right cs).left v)
  cases l <;> cases h <;> decide

end CubicHP.Ratio.Frontier.Interval
