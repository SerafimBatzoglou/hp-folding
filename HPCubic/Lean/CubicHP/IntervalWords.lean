module

public import CubicHP.RunLines

/-! One label per physical marker interval. Short and long empty
intervals use 0 and 10. Crossings keep the actual length class. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval

abbrev blank (a : ℕ) := a = 0 ∨ a = 10
abbrev crossing (a : ℕ) := a ∈ [1,2,3,4,5,6,7,8,13,15,17,18]

def turn (s : Stream) := s.reverse.map flip

theorem turn_append (s t : Stream) : turn (s++t) = turn t ++ turn s := by
  simp [turn]

theorem blank_flip {a : ℕ} (h : blank a) : blank (flip a) := by
  rcases h with rfl|rfl
  · exact Or.inl rfl
  exact Or.inr rfl

theorem crossing_flip {a : ℕ} (h : crossing a) : crossing (flip a) := by
  simp only [crossing,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

/-- The actual physical intervals occupied by one compressed letter. -/
inductive Block : ℕ → Stream → Prop
  | hit {a : ℕ} : crossing a → Block a [a]
  | one {a : ℕ} : blank a → Block 0 [a]
  | many {s : Stream} : 2 ≤ s.length → (∀ a ∈ s, blank a) → Block 9 s

inductive Unpack : Stream → Stream → Prop
  | nil : Unpack [] []
  | cons {a : ℕ} {s c v : Stream} : Block a s → Unpack c v → Unpack (a::c) (s++v)

variable {s t u v : Stream} {a : ℕ}

theorem Block.nonempty (h : Block a s) : s ≠ [] := by
  cases h with
  | hit | one => simp
  | many l _ => intro e; simp [e] at l

theorem Block.turn (h : Block a s) : Block (flip a) (Interval.turn s) := by
  cases h with
  | hit x => exact .hit (crossing_flip x)
  | one x => exact .one (blank_flip x)
  | many l b =>
    refine Block.many (by simpa [Interval.turn]) ?_
    intro x m
    obtain ⟨z,q,rfl⟩ := List.mem_map.mp m
    exact blank_flip (b z (List.mem_reverse.mp q))

theorem Block.single (h : Block a s) : Unpack [a] s := by
  simpa only [List.append_nil] using Unpack.cons h .nil

theorem Unpack.append (a : Unpack s t) (b : Unpack u v) : Unpack (s++u) (t++v) := by
  induction a with
  | nil => exact b
  | cons h _ ih =>
    rw [List.cons_append,List.append_assoc]
    exact .cons h ih

theorem Unpack.turn (h : Unpack s t) : Unpack (Interval.turn s) (Interval.turn t) := by
  induction h with
  | nil => exact .nil
  | @cons x s c v b _ ih =>
    rw [turn_append,show Interval.turn (x::c) = Interval.turn c ++ [flip x] by
      simp [Interval.turn]]
    exact ih.append b.turn.single

theorem Unpack.length (h : Unpack s t) : s.length ≤ t.length := by
  induction h with
  | nil => exact le_rfl
  | cons b _ ih =>
    have e := List.length_pos_iff.mpr b.nonempty
    rw [List.length_cons,List.length_append]
    omega

end CubicHP.Ratio.Frontier.Interval
