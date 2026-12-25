module

public import CubicHP.IntervalDecode

/-! Delayed resets and the two-singleton pattern. All waiting lengths
are unrestricted in the proof, even if a compressed pattern is short. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval
open Bands

variable {s ms : Stream} {a b c m : ℕ} {l h : Bool}

theorem find_reset (v : Stream) (endShort : Short a) : ∃ t u, v++[a] = t++u ∧ Reset t := by
  induction v with
  | nil => exact ⟨[a],[],rfl,.now endShort⟩
  | cons b v ih =>
    by_cases p : Short b
    · exact ⟨[b],_,rfl,.now p⟩
    obtain ⟨t,u,e,g⟩ := ih
    exact ⟨b::t,u,by rw [List.cons_append,e]; rfl,.later p g⟩

theorem leading (v : Stream) (p : a ∈ [4,5,8,15,18]) (f : Short b) :
    Can l h (a::(v++[b])) (weightOf .u35 l h) := by
  obtain ⟨t,u,e,g⟩ := find_reset v f
  rw [e]
  have e : a ∈ [4,5,15] ∨ a ∈ [8,18] := by simp at p ⊢; grind
  rcases e with q|q
  · exact (Can.one (.lead q g)).right u
  have plain : Can l h [a] (weightOf .u35 l h) := by
    have b : ∀ l h, (120,weightOf .u35 l h) ∈ book l h := by decide +kernel
    refine Can.one (.fixed (b l h) (by decide +kernel) ?_)
    change Match [393664] [a]
    refine .cons (.inr ?_) .nil
    simp at q
    rcases q with rfl|rfl <;> decide
  exact plain.right (t++u)

theorem joining (a : ℕ) (v : Stream) (f : Short b) :
    Can l h (2::a::(v++[b])) (weightOf .plain15 l h) := by
  obtain ⟨t,u,e,g⟩ := find_reset v f
  rw [e]
  exact (Can.one (.join a g)).right u

theorem delaying (a : ℕ) (v : Stream) (p : b ∈ [3,13]) (f : Short c) :
    Can l h (a::b::(v++[c])) (weightOf .u70 l h) := by
  obtain ⟨t,u,e,g⟩ := find_reset v f
  rw [e]
  apply Can.right u (s := a::b::t)
  cases g with
  | now x => exact (Can.one (.pad p x)).left [a]
  | later x r => exact .one (.delay a p x r)

theorem lead_rule (p : Opened (m::(ms++[2])) s) (q : allows m [4,5,8,15,18]) :
    Can l h s (weightOf .u35 l h) := by
  obtain ⟨a,t,rfl,g,k⟩ := p.letter _ q
  obtain ⟨v,rfl⟩ := k.ends ms
  exact leading v g (.inr rfl)

theorem join_rule (p : Opened (4::m::(ms++[2])) s) :
    Can l h s (weightOf .plain15 l h) := by
  obtain ⟨t,rfl,k⟩ := p.two
  obtain ⟨a,u,rfl⟩ := k.before_end
  exact joining a u (.inr rfl)

theorem delay_rule (p : Opened (star::8200::(ms++[2])) s) :
    Can l h s (weightOf .u70 l h) := by
  obtain ⟨u,a,t,rfl,q⟩ := p.prev
  obtain ⟨b,v,rfl,g,k⟩ := q.letter [3,13] (by decide)
  obtain ⟨z,rfl⟩ := k.ends ms
  exact (delaying a z g (.inr rfl)).left u

theorem two_rule (p : Opened [4,513,4,m] s) :
    Can l h s (weightOf .plain15 l h) := by
  obtain ⟨t,rfl,q⟩ := p.two
  obtain ⟨xs,v,rfl,ne,e,k⟩ := q.empties
  obtain ⟨w,rfl,g⟩ := k.two
  obtain ⟨b,bs,rfl⟩ := List.exists_cons_of_ne_nil g.nonempty
  obtain ⟨u,a,rfl⟩ := peel ne
  have z := e a (by simp)
  rw [List.append_assoc]
  rcases z with rfl|rfl
  · cases u with
    | nil => exact (Can.one (.across b)).right bs
    | cons a u =>
      simpa only [List.cons_append,List.append_assoc] using
        (joining (l := l) (h := h) a u (b := 0) (.inl rfl)).right (2::b::bs)
  exact ((Can.one (.padLong b)).right bs).left (2::u)

end CubicHP.Ratio.Frontier.Interval
