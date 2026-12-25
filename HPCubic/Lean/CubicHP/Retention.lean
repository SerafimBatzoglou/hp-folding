module

public import CubicHP.Tally

/-! Balanced timestamps with the even-to-odd switch priority of cyclic.retain_turns. -/
@[expose] public section
namespace CubicHP.Ratio.Retain
open Letter
open scoped Classical
noncomputable section

def pool (w : Word) (p i : ℕ) : Prop := w[i]? = some H ∧ i % 2 = p

def turn (w : Word) (i j : ℕ) : Prop :=
  pool w 0 i ∧ pool w 1 j ∧ i < j ∧ ∀ t < j, i < t → w[t]? ≠ some H

def held (w : Word) (p i : ℕ) : Prop :=
  if p = 0 then ∃ j < w.length, turn w i j else ∃ j < w.length, turn w j i

def spare (w : Word) (p i : ℕ) : Prop := pool w p i ∧ ¬ held w p i

def pick (w : Word) (p i : ℕ) : Prop :=
  pool w p i ∧ (held w p i ∨
    tally (spare w p) i < minority w - tally (held w p) w.length)

def keep (w : Word) (i : ℕ) : Prop := pick w (i % 2) i

def stamp (w : Word) : ℕ → ℕ := tally.locate (keep w) w.length

variable {w : Word} {i j t p : ℕ}

theorem pool.lt (a : pool w p i) : i < w.length :=
  (List.getElem?_eq_some_iff.mp a.1).choose

theorem turn.left (a : turn w i j) (b : turn w t j) : i = t := by
  rcases lt_trichotomy i t with l|l|l
  · exact False.elim (a.2.2.2 t b.2.2.1 l b.1.1)
  · exact l
  · exact False.elim (b.2.2.2 i a.2.2.1 l a.1.1)

theorem turn.right (a : turn w i j) (b : turn w i t) : j = t := by
  rcases lt_trichotomy j t with l|l|l
  · exact False.elim (b.2.2.2 j l a.2.2.1 a.2.1.1)
  · exact l
  · exact False.elim (a.2.2.2 t l b.2.2.1 b.2.1.1)

theorem left_iff : held w 0 i ↔ ∃ j < w.length, turn w i j := by simp [held]
theorem right_iff : held w 1 i ↔ ∃ j < w.length, turn w j i := by simp [held]

theorem held_pool (hp : p < 2) (a : held w p i) : pool w p i := by
  rcases show p = 0 ∨ p = 1 by omega with rfl|rfl
  · obtain ⟨_,_,h⟩ := left_iff.mp a
    exact h.1
  · obtain ⟨_,_,h⟩ := right_iff.mp a
    exact h.2.1

theorem pairs (w : Word) :
    tally (held w 0) w.length = tally (held w 1) w.length := by
  let f := fun i (hi : i ∈ (Finset.range w.length).filter (held w 0)) =>
    (left_iff.mp (Finset.mem_filter.mp hi).2).choose
  have good (i : ℕ) (hi : i ∈ (Finset.range w.length).filter (held w 0)) :
      turn w i (f i hi) := (left_iff.mp (Finset.mem_filter.mp hi).2).choose_spec.2
  apply Finset.card_bij f
  · intro i hi
    have a := good i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr a.2.1.lt,
      right_iff.mpr ⟨i,a.1.lt,a⟩⟩
  · intro i hi j hj e
    have a := good i hi
    rw [e] at a
    exact a.left (good j hj)
  · intro j hj
    obtain ⟨i,hi,a⟩ := right_iff.mp (Finset.mem_filter.mp hj).2
    have b := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,
      left_iff.mpr ⟨j,a.2.1.lt,a⟩⟩
    exact ⟨i,b,(good i b).right a⟩

theorem total (w : Word) (p : ℕ) : tally (pool w p) w.length = (color w p).card := by
  rw [tally.sum,← show (∑ i ∈ hs w, if i.val % 2 = p then 1 else 0 : ℕ) =
      (color w p).card by simp [color],← Cost.sumH w (fun i => if i % 2 = p then 1 else 0)]
  apply Finset.sum_congr rfl
  intro i _
  simp only [pool]
  split_ifs <;> simp_all

theorem available (hp : p < 2) (w : Word) :
    (color w p).card = tally (held w p) w.length + tally (spare w p) w.length := by
  rw [← total,tally.split (pool w p) (held w p)]
  exact congrArg (· + tally (spare w p) w.length)
    (tally.congr fun _ _ => and_iff_right_of_imp (held_pool hp))

theorem capacity (hp : p < 2) (w : Word) : tally (held w p) w.length ≤ minority w := by
  have a := available (p := 0) (by decide) w
  have b := available (p := 1) (by decide) w
  have e := pairs w
  unfold minority
  rcases show p = 0 ∨ p = 1 by omega with rfl|rfl <;> omega

theorem pick_count (hp : p < 2) (w : Word) : tally (pick w p) w.length = minority w := by
  let m := minority w - tally (held w p) w.length
  have a : tally (fun i => pick w p i ∧ held w p i) w.length = tally (held w p) w.length :=
    tally.congr fun _ _ => ⟨And.right,fun h => ⟨⟨held_pool hp h,Or.inl h⟩,h⟩⟩
  have b : tally (fun i => pick w p i ∧ ¬held w p i) w.length =
      tally (fun i => spare w p i ∧ tally (spare w p) i < m) w.length := by
    apply tally.congr
    intro i _
    unfold pick m spare
    tauto
  rw [tally.split (pick w p) (held w p),a,b,tally.quota]
  have c := capacity hp w
  have d := available hp w
  have u : minority w ≤ (color w p).card := by
    unfold minority
    rcases show p = 0 ∨ p = 1 by omega with rfl|rfl <;> omega
  unfold m
  omega

theorem keep_iff : keep w i ∧ i % 2 = p ↔ pick w p i := by
  constructor
  · rintro ⟨a,rfl⟩
    exact a
  · intro a
    exact ⟨by unfold keep; rwa [a.1.2],a.1.2⟩

theorem turn.kept (h : turn w i j) : keep w i ∧ keep w j :=
  ⟨(keep_iff.mpr (show pick w 0 i from ⟨h.1,Or.inl (left_iff.mpr ⟨j,h.2.1.lt,h⟩)⟩)).1,
   (keep_iff.mpr (show pick w 1 j from ⟨h.2.1,Or.inl (right_iff.mpr ⟨i,h.1.lt,h⟩)⟩)).1⟩

theorem size (w : Word) : tally (keep w) w.length = 2 * minority w := by
  rw [tally.split (keep w) (fun i => i % 2 = 0)]
  have a : (fun i => keep w i ∧ i % 2 = 0) = pick w 0 :=
    funext fun _ => propext keep_iff
  have b : (fun i => keep w i ∧ ¬ i % 2 = 0) = pick w 1 := by
    funext i
    rw [← show (keep w i ∧ i % 2 = 1) = pick w 1 i from propext keep_iff]
    exact propext (and_congr_right fun _ => by omega)
  rw [a,b,pick_count (by decide),pick_count (by decide),two_mul]

theorem spec (h : i < 2 * minority w) :
    stamp w i < w.length ∧ keep w (stamp w i) ∧ tally (keep w) (stamp w i) = i :=
  tally.locate_spec (by rwa [size])

theorem isH (h : i < 2 * minority w) : w[stamp w i]? = some H := (spec h).2.1.1.1

theorem strict (a : i < j) (b : j < 2 * minority w) : stamp w i < stamp w j := by
  exact (tally.locate_lt (p := keep w) (n := w.length) (r := i) (by rw [size]; omega)).mpr
    (by rwa [(spec b).2.2])

theorem balance (hp : p < 2) (w : Word) :
    tally (fun i => stamp w i % 2 = p) (2 * minority w) = minority w := by
  rw [← size w,stamp,tally.pull (keep w) (fun i => i % 2 = p)]
  exact (tally.congr fun _ _ => keep_iff).trans (pick_count hp w)

end
end CubicHP.Ratio.Retain
