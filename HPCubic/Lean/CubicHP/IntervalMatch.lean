module

public import CubicHP.IntervalLines

/-! From a match on compressed letters to a concrete pattern on
a physical subinterval. A leading wildcard may take the last available
interval. A final wildcard may take the first. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval

def star : ℕ := 435199
def base (x : ℕ) := if x = 10 then 0 else x
def Hit (m x : ℕ) := m = star ∨ m.testBit (base x) = true

inductive Match : Stream → Stream → Prop
  | nil : Match [] []
  | cons {m x : ℕ} {ms xs : Stream} : Hit m x → Match ms xs → Match (m::ms) (x::xs)

inductive Opened : Stream → Stream → Prop
  | nil : Opened [] []
  | cons {m x : ℕ} {ms u v : Stream} : m.testBit x = true → Block x u → Opened ms v →
      Opened (m::ms) (u++v)

variable {s t u v ms : Stream} {a x m : ℕ}

theorem Unpack.take (p : Unpack s t) (h : Reads ms s v) :
    ∃ b c, t = b++c ∧ Opened ms b ∧ Unpack v c := by
  induction ms generalizing s t with
  | nil =>
    rw [Reads] at h
    exact ⟨[],t,rfl,.nil,h ▸ p⟩
  | cons m ms ih =>
    cases p with
    | nil => exact False.elim h
    | cons b r =>
      obtain ⟨y,z,e,f,g⟩ := ih r h.2
      exact ⟨_,z,by rw [e,List.append_assoc],.cons h.1 b f,g⟩

theorem Block.tight (b : Block x u) (p : m.testBit x = true) (t : m.testBit 9 = false) :
    ∃ a, u = [a] ∧ m.testBit (base a) = true := by
  cases b with
  | hit h =>
    have z : x ≠ 10 := by intro e; rw [e] at h; exact absurd h (by decide)
    exact ⟨x,rfl,by rwa [base,ite_eq_right z]⟩
  | one h =>
    rcases h with rfl|rfl <;> exact ⟨_,rfl,p⟩
  | many => rw [p] at t; contradiction

def tight : Stream → Bool
  | [] => true
  | m::ms => if m = star then ms.isEmpty else !m.testBit 9 && tight ms

def regular : Stream → Bool
  | [] => true
  | m::ms => if m = star then regular ms else tight (m::ms)

theorem Opened.tight (h : Opened ms s) (p : Interval.tight ms) :
    ∃ u v, s = u++v ∧ Match ms u := by
  induction h with
  | nil => exact ⟨[],[],rfl,.nil⟩
  | @cons m x ms u v r b e ih =>
    rw [Interval.tight] at p
    split at p
    · rename_i y
      simp only [List.isEmpty_iff] at p
      subst ms
      cases e
      obtain ⟨a,l,rfl⟩ := List.exists_cons_of_ne_nil b.nonempty
      exact ⟨[a],_,rfl,.cons (.inl y) .nil⟩
    obtain ⟨t,g⟩ := Bool.and_eq_true_iff.mp p
    obtain ⟨a,rfl,z⟩ := b.tight r (by simpa using t)
    obtain ⟨w,l,rfl,f⟩ := ih g
    exact ⟨a::w,l,rfl,.cons (.inr z) f⟩

theorem peel (h : s ≠ []) : ∃ u a, s = u++[a] := by
  obtain ⟨a,t,e⟩ := List.exists_cons_of_ne_nil (show s.reverse ≠ [] by simpa)
  exact ⟨t.reverse,a,by simpa using congrArg List.reverse e⟩

theorem Opened.middle (h : Opened ms s) (p : regular ms) :
    ∃ u v w, s = u++v++w ∧ Match ms v := by
  induction h with
  | nil => exact ⟨[],[],[],rfl,.nil⟩
  | @cons m x ms u v r b e ih =>
    rw [regular] at p
    split at p
    · rename_i y
      obtain ⟨w,f,g,rfl,t⟩ := ih p
      obtain ⟨l,a,z⟩ := peel (show u++w ≠ [] by simp [b.nonempty])
      refine ⟨l,a::f,g,?_,.cons (.inl y) t⟩
      rw [← List.append_assoc,← List.append_assoc,z]
      simp
    obtain ⟨w,l,z,f⟩ := (Opened.cons r b e).tight p
    exact ⟨[],w,l,z,f⟩

end CubicHP.Ratio.Frontier.Interval
