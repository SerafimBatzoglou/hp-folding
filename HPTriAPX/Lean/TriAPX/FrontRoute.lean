module
public import TriAPX.FrontRead

/-! Synchronize the inlay start times with the two rotated visits,
the initial lead, both bridges and the beginning of the third unit. -/
@[expose] public section
namespace TriAPX.Slots.GuardScale
open Finset
variable {k : ℕ} (S : GuardScale k)

def wing (b : Bool) : S.core.Wing := (S.unit b).wing rfl
def part (b : Bool) := if b then (S.wing true).second else (S.wing false).first

def traced (b : Bool) : (S.unit b).frameText.Traces (S.part b) univ := by
  cases b
  · exact (S.unit false).first_traces rfl
  exact (S.unit true).second_traces rfl

theorem one_time : (S.start false : ℤ) = S.core.lead.len := by
  simp only [start,Bool.false_eq_true,ite_false,Hub.lead]
  exact S.lengths.1

theorem two_time : (S.start true : ℤ) = (S.wing false).across.len := by
  have l : ((S.unit false).frameText.s : ℤ) = (S.wing false).first.len :=
    (S.traced false).length
  have n : (S.step : ℤ) = S.core.north.len := S.lengths.2.1
  have t : (S.initial : ℤ) = S.core.lead.len := S.lengths.1
  change ((S.initial+(S.unit false).frameText.s+S.step : ℕ) : ℤ) =
    S.core.lead.len + (S.wing false).first.len + S.core.north.len
  rw [Nat.cast_add,Nat.cast_add,t,l,n]

theorem three_time : (S.span : ℤ) = ((S.wing false).approach (S.wing true)).len := by
  have l : ((S.unit true).frameText.s : ℤ) = (S.wing true).second.len :=
    (S.traced true).length
  have n : (S.step : ℤ) = S.core.south.len := S.lengths.2.1
  change ((S.start true+(S.unit true).frameText.s+S.step : ℕ) : ℤ) =
    (S.wing false).across.len + ((S.wing true).second.len + S.core.south.len)
  rw [Nat.cast_add,Nat.cast_add,S.two_time,l,n,add_assoc]

variable (C : S.core.Crown)
def path := (S.wing false).complete (S.wing true) C

theorem free : S.core.Open (S.path C) := (S.wing false).open_ends (S.wing true) C

theorem matchAt (b : Bool) (t : ℤ) (l : 0 ≤ t) (u : t ≤ (S.part b).len) :
    (S.path C).atTime ((S.start b : ℤ)+t) = (S.part b).atTime t := by
  cases b
  · rw [S.one_time]
    exact (S.wing false).first_read (S.wing true) C l u
  rw [S.two_time]
  exact (S.wing false).second_read (S.wing true) C l u

theorem suffixAt (t : ℤ) (l : 0 ≤ t) :
    (S.path C).atTime ((S.span : ℤ)+t) = C.path.atTime t := by
  rw [S.three_time]
  exact (S.wing false).third_read (S.wing true) C l

end TriAPX.Slots.GuardScale
