module

public import FccHP.Boundary
public import Mathlib.Algebra.BigOperators.Fin

/-! Write the counts in the physical boundary identity as sums over three-letter windows. -/
@[expose] public section
namespace HP3D
open FccHP Letter
variable {w : Word}

abbrev Test := Option Letter → Letter → Option Letter → ℕ

def left (p : Option Letter) (w : Word) (i : ℕ) : Option Letter :=
  match i with
  | 0 => p
  | j+1 => w[j]?

def tally (t : Test) (p : Option Letter) (w : Word) : ℕ :=
  ∑ i : Idx w, t (left p w i.val) (w.get i) w[i.val+1]?

@[simp] theorem tally_nil (t : Test) (p) : tally t p [] = 0 := by
  change (∑ i : Fin 0, _) = 0
  exact Fin.sum_univ_zero _

theorem tally_cons (t : Test) (p) (c : Letter) (v : Word) :
    tally t p (c :: v) = t p c v.head? + tally t (some c) v := by
  unfold tally
  erw [Fin.sum_univ_succ (n := v.length)]
  congr 1
  · simp [left, List.head?_eq_getElem?]
  · apply Finset.sum_congr rfl
    intro i _
    have e : left p (c :: v) (i.val + 1) = left (some c) v i.val := by
      cases i.val with
      | zero => rfl
      | succ k => simp [left]
    simp only [Fin.val_succ, e, List.getElem?_cons_succ]
    rfl

def crosses (c : Letter) (b : Option Letter) : ℕ :=
  if b = some (if c = H then P else H) then 1 else 0

theorem crosses_eq (c : Letter) (b : Option Letter) :
    crosses c b = 1 ↔ ∃ d, b = some d ∧ c ≠ d := by
  cases c <;> cases b with
  | none => simp [crosses]
  | some d => cases d <;> simp [crosses]

theorem left_iff (i : Idx w) (d : Letter) :
    left none w i.val = some d ↔
      ∃ j : Idx w, j.val + 1 = i.val ∧ w.get j = d := by
  cases e : i.val with
  | zero => simp [left]
  | succ n =>
    have hn : n < w.length := by omega
    rw [left, List.getElem?_eq_getElem hn, Option.some.injEq]
    refine ⟨fun h => ⟨⟨n, hn⟩, rfl, h⟩, ?_⟩
    rintro ⟨j, hj, rfl⟩
    have eq : j = ⟨n, hn⟩ := Fin.ext (Nat.succ.inj hj)
    subst j
    rfl

theorem right_iff (i : Idx w) (d : Letter) :
    w[i.val+1]? = some d ↔
      ∃ j : Idx w, i.val + 1 = j.val ∧ w.get j = d := by
  rw [List.getElem?_eq_some_iff]
  constructor
  · rintro ⟨h,hd⟩
    exact ⟨⟨_,h⟩,rfl,hd⟩
  · rintro ⟨j,h,rfl⟩
    have l : i.val + 1 < w.length := by omega
    refine ⟨l, ?_⟩
    exact congrArg w.get (Fin.ext h)

private theorem one_side (s : Finset (Idx w)) (c : Letter) (b : Option Letter)
    (bound : s.card ≤ 1) (side : s.Nonempty ↔ ∃ d, b = some d ∧ c ≠ d) :
    s.card = crosses c b := by
  rw [← crosses_eq, ← Finset.card_pos] at side
  have r : crosses c b ≤ 1 := by unfold crosses; split_ifs <;> omega
  omega

theorem alt_card (i : Idx w) :
    (alt i).card = crosses (w.get i) (left none w i.val) + crosses (w.get i) w[i.val+1]? := by
  let l := (alt i).filter fun j => j.val + 1 = i.val
  let r := (alt i).filter fun j => ¬ j.val + 1 = i.val
  have partition : l.card + r.card = (alt i).card :=
    Finset.card_filter_add_card_filter_not _
  rw [← partition]
  congr 1
  · apply one_side
    · apply Finset.card_le_one.mpr
      intro a ha b hb
      exact Fin.ext (Nat.succ.inj ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm))
    · constructor
      · rintro ⟨j,m⟩
        obtain ⟨a,e⟩ := Finset.mem_filter.mp m
        exact ⟨w.get j, (left_iff i _).mpr ⟨j,e,rfl⟩, (mem_alt.mp a).2⟩
      · rintro ⟨d,h,n⟩
        obtain ⟨j,e,rfl⟩ := (left_iff i _).mp h
        exact ⟨j, Finset.mem_filter.mpr ⟨mem_alt.mpr ⟨Or.inr e,n⟩,e⟩⟩
  · have spec (j : Idx w) : j ∈ r ↔ i.val + 1 = j.val ∧ w.get i ≠ w.get j := by
      simp only [r, Finset.mem_filter, mem_alt, Along]
      constructor
      · exact fun h => ⟨h.1.1.resolve_right h.2, h.1.2⟩
      · exact fun h => ⟨⟨Or.inl h.1,h.2⟩,by omega⟩
    apply one_side
    · apply Finset.card_le_one.mpr
      intro a ha b hb
      exact Fin.ext (((spec a).mp ha).1.symm.trans ((spec b).mp hb).1)
    · constructor
      · rintro ⟨j,m⟩
        obtain ⟨e,n⟩ := (spec j).mp m
        exact ⟨w.get j, (right_iff i _).mpr ⟨j,e,rfl⟩, n⟩
      · rintro ⟨d,h,n⟩
        obtain ⟨j,e,rfl⟩ := (right_iff i _).mp h
        exact ⟨j,(spec j).mpr ⟨e,n⟩⟩

end HP3D
