module

public import SquareHP.Cells

/-! An exact test for a nonzero reading of a cell. -/
@[expose] public section
namespace SquareHP.Rails.Size.Program.Cell
variable {s : Size} {B : s.Program} {f : Fold B.schedule.tape.word} (C : B.Cell f)
  {t r m : ℕ} {c : Bool}

def term (t : ℕ) (c : Bool) (r : ℕ) : ℤ :=
  if C.page r = c then probe t (C.p r) (C.q r) - probe t (C.p (r+1)) (C.q (r+1)) else 0

theorem reading (ht : t+1 < B.schedule.tape.word.length) (c : Bool) :
    f.sample c C.value t = ∑ r ∈ Finset.Ico C.l C.h, C.term t c r :=
  C.pair.read B.tailed ht c

theorem term_hit (a : C.l ≤ r) (b : r < C.h) (ne : C.term t c r ≠ 0) :
    ∃ m, C.Hit t c r m := by
  unfold term at ne
  split at ne
  next e =>
    by_cases x : probe t (C.p r) (C.q r) = 0
    · exact ⟨r+1,a,b,e,by omega,le_rfl,by unfold covers; omega⟩
    · exact ⟨r,a,b,e,le_rfl,by omega,x⟩
  next => exact False.elim (ne rfl)

variable {C}

theorem Hit.term_ne (x : C.Hit t c r m) : C.term t c r ≠ 0 := by
  have u := x.lower
  have v := x.upper
  have y := x.step
  rw [term,ite_eq_left x.side]
  rcases (show m = r ∨ m = r+1 by omega) with e|e
  · subst m
    have no : ¬C.covers t (r+1) := fun z =>
      (Nat.ne_of_lt (Nat.lt_succ_self r)) (C.same_row C x.bot x.top.le
        (Nat.le_succ_of_le x.bot) x.top y z)
    unfold covers at no y
    omega
  · subst m
    have no : ¬C.covers t r := fun z =>
      (Nat.ne_of_lt (Nat.lt_succ_self r)) (C.same_row C x.bot x.top.le
        (Nat.le_succ_of_le x.bot) x.top z y)
    unfold covers at no y
    omega

theorem Hit.read_ne (x : C.Hit t c r m) (low : 672*(s.ceiling-f.score) < s.mobile)
    (ht : t+1 < B.schedule.tape.word.length) : f.sample c C.value t ≠ 0 := by
  rw [C.reading ht,Finset.sum_eq_single_of_mem r (Finset.mem_Ico.mpr ⟨x.bot,x.top⟩)]
  · exact x.term_ne
  intro k hk ne
  obtain ⟨a,b⟩ := Finset.mem_Ico.mp hk
  by_contra nonzero
  obtain ⟨n,y⟩ := C.term_hit a b nonzero
  exact ne (y.unique x low).1

variable (C)

theorem hit (ht : t+1 < B.schedule.tape.word.length) (ne : f.sample c C.value t ≠ 0) :
    ∃ r m, C.Hit t c r m := by
  rw [C.reading ht] at ne
  obtain ⟨r,hr,h⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
  obtain ⟨a,b⟩ := Finset.mem_Ico.mp hr
  exact ⟨r,C.term_hit a b h⟩

theorem unit_sample (low : 672*(s.ceiling-f.score) < s.mobile)
    (ht : t+1 < B.schedule.tape.word.length) (c : Bool) :
    -1 ≤ f.sample c C.value t ∧ f.sample c C.value t ≤ 1 := by
  by_cases ne : f.sample c C.value t = 0
  · omega
  obtain ⟨r,m,x⟩ := C.hit ht ne
  rw [C.reading ht,Finset.sum_eq_single_of_mem r (Finset.mem_Ico.mpr ⟨x.bot,x.top⟩)]
  · rw [term,ite_eq_left x.side]
    have no : ¬(C.covers t r ∧ C.covers t (r+1)) := by
      rintro ⟨y,z⟩
      exact (Nat.ne_of_lt (Nat.lt_succ_self r)) (C.same_row C x.bot x.top.le
        (Nat.le_succ_of_le x.bot) x.top y z)
    unfold covers probe at no
    unfold probe
    split_ifs at * <;> omega
  intro k hk diff
  obtain ⟨a,b⟩ := Finset.mem_Ico.mp hk
  by_contra nonzero
  obtain ⟨n,y⟩ := C.term_hit a b nonzero
  exact diff (y.unique x low).1

theorem unit_value (low : 672*(s.ceiling-f.score) < s.mobile) (z : Site) :
    -1 ≤ C.value z ∧ C.value z ≤ 1 := by
  let op := fun u _v : ℤ => if -1 ≤ u ∧ u ≤ 1 then (0 : ℤ) else 1
  have e : op (C.value z) (C.value z) = 0 := by
    apply C.visible.relation C.visible C.vanishes C.vanishes op (by decide) _ _ z
    · intro t ht c
      exact ite_eq_left (C.unit_sample low ht c)
    · intro a b
      unfold op
      split_ifs <;> omega
  unfold op at e
  split at e <;> omega

end SquareHP.Rails.Size.Program.Cell
