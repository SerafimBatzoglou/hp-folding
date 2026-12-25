module

public import SquareHP.Forest

/-! Spelling a binary word by a list of step counts. There are a hydrophobic
    letters of the first parity followed by b of the other parity. -/
@[expose] public section
namespace SquareHP

/-- The last distance counts the trailing P letters. Only the first a+b
    entries of the spacing function are read. -/
structure Spacers (a b : ℕ) where
  lead : ℕ
  gap : ℕ → ℕ
  left : 0 < lead
  wide : ∀ i, i < a+b → 3 ≤ gap i
  odd : ∀ i, i+1 < a+b → (gap i % 2 = 1 ↔ i+1 = a)

namespace Spacers
variable {a b : ℕ} (s : Spacers a b)

def tick (i : ℕ) := s.lead + ∑ j ∈ Finset.range i, s.gap j

@[simp] theorem tick_zero : s.tick 0 = s.lead := by simp [tick]

theorem next (i : ℕ) : s.tick (i+1) = s.tick i + s.gap i := by
  simp [tick, Finset.sum_range_succ, Nat.add_assoc]

theorem mono : Monotone s.tick := by
  apply monotone_nat_of_le_succ
  intro i
  rw [s.next]
  omega

theorem sep {i j : ℕ} (lt : i < j) (hi : i < a+b) :
    s.tick i + 3 ≤ s.tick j := by
  have step := s.mono (show i+1 ≤ j from lt)
  rw [s.next] at step
  have := s.wide i hi
  omega

theorem tick_lt {i j : ℕ} (hi : i < a+b) : s.tick i < s.tick j ↔ i < j := by
  constructor
  · exact fun h => lt_of_not_ge fun e => not_le.mpr h (s.mono e)
  · intro h
    have := s.sep h hi
    omega

def word : Word :=
  List.ofFn fun i : Fin (s.tick (a+b)+1) =>
    if ∃ r : Fin (a+b), s.tick r.val = i.val then Letter.H else Letter.P

@[simp] theorem length : s.word.length = s.tick (a+b)+1 := by simp [word]

def rank (r : Fin (a+b)) : Idx s.word :=
  ⟨s.tick r.val, by rw [s.length]; exact Nat.lt_succ_of_le (s.mono r.isLt.le)⟩

@[simp] theorem rank_val (r : Fin (a+b)) : (s.rank r).val = s.tick r.val := rfl

theorem rank_lt {r t : Fin (a+b)} : s.rank r < s.rank t ↔ r < t :=
  s.tick_lt r.isLt

theorem injective : Function.Injective s.rank := by
  intro r t eq
  rcases lt_trichotomy r t with h|h|h
  · exact False.elim (ne_of_lt (s.rank_lt.mpr h) eq)
  · exact h
  · exact False.elim (ne_of_gt (s.rank_lt.mpr h) eq)

theorem letters (i : Idx s.word) :
    i ∈ hs s.word ↔ ∃ r, s.rank r = i := by
  rw [mem_hs]
  simp_rw [show ∀ r, s.rank r = i ↔ s.tick r.val = i.val from fun _ => Fin.ext_iff]
  rw [List.get_eq_getElem]
  simp only [word, List.getElem_ofFn]
  simp

theorem marked (r : Fin (a+b)) : s.rank r ∈ hs s.word := (s.letters _).mpr ⟨r,rfl⟩

theorem capped : Capped s.word := by
  intro i hi
  obtain ⟨r,rfl⟩ := (s.letters i).mp hi
  rw [s.rank_val,s.length]
  have h := s.mono (Nat.zero_le r.val)
  rw [s.tick_zero] at h
  have := s.left
  have t := s.sep r.isLt r.isLt
  omega

theorem privateP : PrivateP s.word := by
  intro p _ i hi j hj ip jp
  obtain ⟨r,rfl⟩ := (s.letters i).mp hi
  obtain ⟨t,rfl⟩ := (s.letters j).mp hj
  simp only [Along, rank_val] at ip jp
  rcases lt_trichotomy r.val t.val with h|h|h
  · have := s.sep h r.isLt
    omega
  · exact congrArg s.rank (Fin.ext h)
  · have := s.sep h t.isLt
    omega

theorem parity {r : ℕ} (hr : r < a+b) :
    (s.tick r % 2 = s.lead % 2 ↔ r < a ∨ a = 0) := by
  induction r with
  | zero => rw [s.tick_zero]; omega
  | succ r ih =>
    have h := ih (by omega)
    have e := s.odd r hr
    rw [s.next]
    omega

theorem split : SplitAt s.word (s.tick a) := by
  intro i hi j hj
  obtain ⟨r,rfl⟩ := (s.letters i).mp hi
  obtain ⟨t,rfl⟩ := (s.letters j).mp hj
  rw [s.rank_val, s.rank_val, s.tick_lt r.isLt, s.tick_lt t.isLt]
  have := s.parity r.isLt
  have := s.parity t.isLt
  omega

def firstColor := decide (s.lead % 2 = 0)

theorem color_iff (ha : 0 < a) (r : Fin (a+b)) :
    evenIdx (s.rank r) = s.firstColor ↔ r.val < a := by
  have h := s.parity r.isLt
  unfold evenIdx firstColor
  rw [s.rank_val]
  by_cases e : s.lead % 2 = 0
  · simp [e]
    omega
  · simp [e]
    omega

theorem total : (hs s.word).card = a+b := by
  have e : hs s.word = Finset.univ.image s.rank := by
    ext i
    simp [s.letters i, -mem_hs]
  rw [e, Finset.card_image_of_injective _ s.injective, Finset.card_univ, Fintype.card_fin]

def first (r : Fin a) : Fin (a+b) := ⟨r.val,by omega⟩

theorem first_count (ha : 0 < a) : (side s.word s.firstColor).card = a := by
  let g : Fin a → Idx s.word := fun r => s.rank (first r)
  have inj : Function.Injective g := by
    intro i j h
    exact Fin.ext (congrArg (@Fin.val (a+b)) (s.injective h))
  have eq : side s.word s.firstColor = Finset.univ.image g := by
    ext i
    rw [mem_side, Finset.mem_image]
    constructor
    · rintro ⟨m,c⟩
      obtain ⟨r,rfl⟩ := (s.letters i).mp m
      exact ⟨⟨r.val,(s.color_iff ha r).mp c⟩, Finset.mem_univ _,rfl⟩
    · rintro ⟨r,_,rfl⟩
      exact ⟨s.marked _,(s.color_iff ha _).mpr r.isLt⟩
  rw [eq, Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin]

theorem second_count (ha : 0 < a) : (side s.word (!s.firstColor)).card = b := by
  have h := Finset.card_union_of_disjoint (disjoint_side s.word s.firstColor)
  rw [split_side, s.total, s.first_count ha] at h
  omega

end Spacers
end SquareHP
