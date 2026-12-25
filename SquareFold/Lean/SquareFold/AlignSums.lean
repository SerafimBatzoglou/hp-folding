module

public import SquareFold.AlignEmit

/-! Elementary list summation for optional matches and their two
projections. No assumption that the slot values are distinct. -/
@[expose] public section
namespace SquareFold.Alignment

variable {α β γ δ : Type}

def zeroOpt (f : α → ℤ) (x : Option α) := (x.map f).getD 0

theorem sum_some (A : List α) (a : α → Option γ) (f : γ → ℤ) :
    tally (A.filterMap a) f = tally A (fun x => zeroOpt f (a x)) := by
  induction A with
  | nil => rfl
  | cons x A ih =>
    change _ = zeroOpt f (a x) + tally A _
    rw [List.filterMap_cons,← ih]
    cases a x with
    | none => simp [zeroOpt]
    | some => rfl

theorem cross_some (A : List α) (B : List β) (a : α → Option γ) (b : β → Option δ)
    (f : γ → δ → ℤ) :
    cross A B (fun x y => opt f (a x) (b y)) = cross (A.filterMap a) (B.filterMap b) f := by
  rw [cross,cross,sum_some]
  congr 1
  funext x
  cases a x with
  | none => exact tally_empty _
  | some u =>
    change _ = tally (B.filterMap b) (f u)
    rw [sum_some]
    congr 1
    funext y
    cases b y <;> rfl

theorem tally_perm {A B : List α} (p : A.Perm B) (f : α → ℤ) :
    tally A f = tally B f := (p.map f).sum_eq

theorem cross_perm {A A' : List α} {B B' : List β} (h : A.Perm A') (g : B.Perm B')
    (f : α → β → ℤ) : cross A B f = cross A' B' f := by
  unfold cross
  rw [tally_perm h]
  exact congrArg (tally A') (funext fun _ => tally_perm g _)

theorem tally_sub (A : List α) (f g : α → ℤ) :
    tally A (fun x => f x-g x) = tally A f - tally A g := by
  induction A with
  | nil => rfl
  | cons x A ih =>
    simp only [tally,List.map_cons,List.sum_cons] at *
    omega

theorem cross_sub (A : List α) (B : List β) (f g : α → β → ℤ) :
    cross A B (fun x y => f x y-g x y) = cross A B f - cross A B g := by
  simp only [cross,tally_sub]

theorem cross_map (A : List α) (B : List β) (a : α → γ) (b : β → δ)
    (f : γ → δ → ℤ) : cross A B (fun x y => f (a x) (b y)) = cross (A.map a) (B.map b) f := by
  simp only [cross,tally,List.map_map,Function.comp_def]

theorem cross_swap (A : List α) (B : List β) (f : α → β → ℤ) :
    cross A B f = cross B A (fun y x => f x y) := tally_swap A B f

end SquareFold.Alignment
