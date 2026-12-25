module

public import SquareHP.Gaps

/-! The exact exterior lengths of RAILS. The local row distances are
    arbitrary valid programs. There are nineteen ordinary joins and one
    odd turn between blocks. -/
@[expose] public section
namespace SquareHP.Rails.Size

structure Program (s : Size) where
  intra : ℕ → ℕ → ℕ
  ordinary : ∀ r, r < 21 → ∀ j, j+1 < s.width r →
    4 ≤ intra r j ∧ intra r j % 2 = 0
  S : ℕ
  evenS : S % 2 = 0

def guardSpan (s : Size) := (s.guards/2 - 1)*118

theorem Schedule.arms_label {s : Size} (P : s.Schedule) (h : P.Separated) :
    (P.arms h).label = P.label := rfl

theorem Schedule.arms_site {s : Size} (P : s.Schedule) (h : P.Separated) (p : Mark s) :
    (P.arms h).label (p.site P.tape).val = p.arm := by
  rw [P.arms_label h,P.label_site]

namespace Program
variable {s : Size} (B : s.Program)

def rowLength (t : ℕ) :=
  ∑ j ∈ Finset.range (s.width (row t)-1), B.intra (row t) j

def E := (∑ t ∈ Finset.range 21, B.rowLength t) + 20*s.largest
def R := 2*(B.E+1)^2

def lowerRow (t : ℕ) := if t < 11 then 2*t else 39-2*t

theorem pair {t : ℕ} (h : t < 20) (ne : t ≠ 10) :
    lowerRow t ≤ 18 ∧
    ((row t = lowerRow t ∧ row (t+1) = lowerRow t+2) ∨
     (row (t+1) = lowerRow t ∧ row t = lowerRow t+2)) := by
  unfold row lowerRow
  split_ifs <;> omega

def outside (t : ℕ) :=
  if t = 10 then 2*B.R+1
  else
    let i := lowerRow t
    B.S + 2*s.guardSpan + 6*(B.R+20-i) + 40 - 2*i - 2

theorem budget : 21 ≤ 20*s.largest := by
  have := s.lower
  unfold largest guards anchor
  omega

theorem large : 2 ≤ B.R := by
  have := Nat.pow_le_pow_left (show 1 ≤ B.E+1 by omega) 2
  unfold R
  omega

theorem outside_size {t : ℕ} (ht : t < 20) :
    B.R < B.outside t ∧ (B.outside t % 2 = 1 ↔ t = 10) := by
  have := B.evenS
  have := B.large
  by_cases ne : t = 10
  · rw [outside,ite_eq_left ne]
    omega
  · have := (pair ht ne).1
    rw [outside,ite_eq_right ne]
    dsimp only
    omega

def bound := B.E + 1 + ∑ t ∈ Finset.range 20, B.outside t
def tail := B.bound^2 + 1

theorem tail_size : (B.E+1)^2 < B.tail ∧ 3 ≤ B.tail := by
  have h := budget (s := s)
  have a := Nat.pow_le_pow_left (show B.E+1 ≤ B.bound by unfold bound; omega) 2
  have b := Nat.pow_le_pow_left (show 2 ≤ B.E+1 by unfold E; omega) 2
  unfold tail
  omega

def schedule : s.Schedule where
  lead := B.tail
  intra := B.intra
  join t := if t < 20 then B.outside t else B.tail
  positive := lt_of_lt_of_le (by decide) B.tail_size.2
  ordinary := B.ordinary
  exterior t _ := by
    split
    next ht =>
      have := B.large
      have := (B.outside_size ht).1
      omega
    next => exact B.tail_size.2
  orientation t ht := by rw [ite_eq_left ht]; exact (B.outside_size ht).2

theorem total :
    (∑ t ∈ Finset.range 21, B.schedule.span t) + 20*s.largest = B.E := by
  unfold E
  apply congrArg (fun z => z + 20*s.largest)
  apply Finset.sum_congr rfl
  intro t ht
  exact B.schedule.span_sum (Finset.mem_range.mp ht)

theorem core_bound : B.schedule.core ≤ B.bound := by
  have eq : (∑ j ∈ Finset.range 20, B.schedule.join j) =
      ∑ j ∈ Finset.range 20, B.outside j :=
    Finset.sum_congr rfl fun _ hj => ite_eq_left (Finset.mem_range.mp hj)
  rw [Schedule.core,eq,bound,← B.total]
  omega

theorem tailed : Tailed B.schedule.tape.word := by
  have h := Nat.pow_le_pow_left B.core_bound 2
  have e : B.schedule.core^2 < B.tail := Nat.lt_succ_of_le h
  exact B.schedule.tailed e e

theorem separated : B.schedule.Separated := by
  have a := B.schedule.kept_size
  have h := budget (s := s)
  have b := B.total
  have le := Nat.pow_le_pow_left (show B.schedule.kept.card ≤ B.E+1 by omega) 2
  have tail := le.trans_lt B.tail_size.1
  refine ⟨tail,fun t _ => ?_⟩
  change B.schedule.kept.card^2 < if t < 20 then B.outside t else B.tail
  split
  next ht =>
    have := (B.outside_size ht).1
    unfold R at this
    omega
  next => exact tail

noncomputable abbrev arms : Arms B.schedule.tape.word 21 := B.schedule.arms B.separated

theorem arm_site (p : Mark s) :
    B.arms.label (p.site B.schedule.tape).val = p.arm := Schedule.arms_site B.schedule B.separated p

theorem incidence_forest (f : Fold B.schedule.tape.word) :
    (B.arms.incidence f B.tailed).IsAcyclic := B.arms.forest f B.tailed

theorem edge_injective (f : Fold B.schedule.tape.word) :
    Function.Injective (B.arms.bar f) := B.arms.bar_injective f B.tailed

end Program
end SquareHP.Rails.Size
