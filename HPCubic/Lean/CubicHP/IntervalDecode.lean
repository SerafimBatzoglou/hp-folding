module

public import CubicHP.IntervalOffers

/-! Eliminate tests on compressed masks. Only a compressed multiple
of empty intervals can contribute more than one physical atom. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval

def alphabet : Stream := [0,1,2,3,4,5,6,7,8,10,13,15,17,18]

def allows (m : ℕ) (xs : Stream) :=
  !m.testBit 9 && alphabet.all (fun a => !m.testBit (base a) || xs.contains a)

variable {s t v ms : Stream} {m x : ℕ}

theorem Block.valid (h : Block x s) : ∀ a ∈ s, a ∈ alphabet := by
  have blanks : ∀ a, blank a → a ∈ alphabet := by
    rintro _ (rfl|rfl) <;> decide
  cases h with
  | one b => simpa using blanks _ b
  | many _ g => exact fun a m => blanks _ (g _ m)
  | hit p =>
    simp only [crossing,List.mem_cons,List.not_mem_nil,or_false] at p
    simp only [alphabet,List.mem_cons,List.not_mem_nil,or_false]
    grind

theorem Block.empty (h : Block x s) (p : Nat.testBit 513 x = true) :
    ∀ a ∈ s, blank a := by
  cases h with
  | one b => simpa using b
  | many _ g => exact g
  | hit g =>
    have a : ∀ x ∈ [1,2,3,4,5,6,7,8,13,15,17,18], Nat.testBit 513 x = false :=
      by decide
    rw [a _ g] at p
    contradiction

theorem Opened.letter (e : Opened (m::ms) s) (xs : Stream) (h : allows m xs) :
    ∃ a u, s = a::u ∧ a ∈ xs ∧ Opened ms u := by
  simp only [allows,Bool.and_eq_true,Bool.not_eq_true'] at h
  cases e with
  | cons p b r =>
    have valid := b.valid
    obtain ⟨a,rfl,g⟩ := b.tight p h.1
    have u := List.all_eq_true.mp h.2 a (valid _ List.mem_cons_self)
    simp [g] at u
    exact ⟨a,_,rfl,u,r⟩

theorem Opened.two (e : Opened (4::ms) s) :
    ∃ u, s = 2::u ∧ Opened ms u := by
  obtain ⟨a,u,rfl,h,g⟩ := e.letter [2] (by decide)
  exact ⟨u,by rw [List.mem_singleton.mp h],g⟩

theorem Opened.nonempty (e : Opened (m::ms) s) : s ≠ [] := by
  cases e with
  | cons _ b _ => simp [b.nonempty]

theorem Opened.empties (e : Opened (513::ms) s) :
    ∃ u v, s = u++v ∧ u ≠ [] ∧ (∀ a ∈ u, blank a) ∧ Opened ms v := by
  cases e with
  | cons p b r => exact ⟨_,_,rfl,b.nonempty,b.empty p,r⟩

theorem Opened.prev (e : Opened (star::ms) s) :
    ∃ u a v, s = u ++ (a::v) ∧ Opened ms v := by
  cases e with
  | cons _ b r =>
    obtain ⟨q,a,f⟩ := peel b.nonempty
    exact ⟨q,a,_,by rw [f,List.append_assoc]; rfl,r⟩

theorem Opened.end1 (e : Opened [2] s) : s = [1] := by
  obtain ⟨a,u,rfl,h,g⟩ := e.letter [1] (by decide)
  cases g
  rw [List.mem_singleton.mp h]

theorem Opened.ends (ms : Stream) (e : Opened (ms++[2]) s) : ∃ u, s = u++[1] := by
  induction ms generalizing s with
  | nil => exact ⟨[],e.end1⟩
  | cons m ms ih =>
    rw [List.cons_append] at e
    cases e with
    | cons _ _ a =>
      obtain ⟨u,rfl⟩ := ih a
      exact ⟨_,(List.append_assoc _ _ _).symm⟩

theorem Opened.before_end (e : Opened (m::(ms++[2])) s) : ∃ a u, s = a::(u++[1]) := by
  cases e with
  | cons _ b g =>
    obtain ⟨u,rfl⟩ := g.ends ms
    obtain ⟨a,v,rfl⟩ := List.exists_cons_of_ne_nil b.nonempty
    exact ⟨a,v++u,by simp⟩

end CubicHP.Ratio.Frontier.Interval
