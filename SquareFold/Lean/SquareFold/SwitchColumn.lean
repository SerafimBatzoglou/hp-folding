module

public import SquareFold.SwitchRows

/-! The exact column charge is the sum of both prices minus four
at a double mark, plus the saving on the one discarded token. -/
@[expose] public section
namespace SquareFold.Alignment

variable {α β : Type}

def face (a : Stamp) : ℤ := if a.1 then 3 else 4
def raw (a : Option Stamp) := (a.map face).getD 0
def countMark (a : Option Stamp) : ℤ := if a.isSome then 1 else 0
def benefit (u : Bool) (a b : Option Stamp) : ℤ :=
  match a,b with
  | some x,some y => saving u x y
  | _,_ => 0

def paidColumn (u : Bool) (a b : Option Stamp) : ℤ :=
  match a,b with
  | some x,some y => if supplies u x.2 y.2 then face y else face x
  | some x,none => face x
  | none,some y => face y
  | none,none => 0

theorem priced (u : Bool) (a b : Option Stamp) :
    paidColumn u a b = raw a + raw b + (-4*countMark a)*countMark b + benefit u a b := by
  cases a with
  | none => cases b <;> simp [paidColumn,raw,countMark,benefit]
  | some x =>
    cases b with
    | none => simp [paidColumn,raw,countMark,benefit]
    | some y =>
      simp [paidColumn,face,raw,countMark,benefit,saving]
      split_ifs <;> omega

theorem tally_empty (L : List α) : tally L (fun _ => 0) = 0 := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    change 0 + tally L (fun _ => 0) = _
    omega

theorem tally_stamp (A : List α) (a : α → Option Stamp)
    (f : Option Stamp → ℤ) (h : f none = 0) :
    tally A (fun x => f (a x)) = tally (A.filterMap a) (fun x => f (some x)) := by
  induction A with
  | nil => rfl
  | cons x A ih =>
    change f (a x) + tally A (fun y => f (a y)) = _
    rw [ih,List.filterMap_cons]
    cases a x with
    | none => rw [h,zero_add]
    | some => rfl

theorem all_savings (u : Bool) (A : List α) (B : List β)
    (a : α → Option Stamp) (b : β → Option Stamp) :
    cross A B (fun x y => benefit u (a x) (b y)) =
      cross (A.filterMap a) (B.filterMap b) (saving u) := by
  rw [cross,tally_stamp A a (fun v => tally B (fun y => benefit u v (b y))) (tally_empty B)]
  unfold cross
  congr 1
  funext x
  exact tally_stamp B b (benefit u (some x)) rfl

theorem tally_const (L : List α) (c : ℤ) : tally L (fun _ => c) = L.length * c := by
  induction L with
  | nil => simp [tally]
  | cons x L ih =>
    change c + tally L (fun _ => c) = _
    rw [ih,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]

theorem column_sum (u : Bool) (A : List α) (B : List β)
    (a : α → Option Stamp) (b : β → Option Stamp) :
    cross A B (fun x y => paidColumn u (a x) (b y)) =
      (B.length:ℤ)*tally A (raw ∘ a) + (A.length:ℤ)*tally B (raw ∘ b) +
      -4*tally A (countMark ∘ a)*tally B (countMark ∘ b) +
      cross (A.filterMap a) (B.filterMap b) (saving u) := by
  simp only [priced,cross_add,all_savings,cross_mul,tally_mul_left]
  simp only [cross,tally_const,tally_mul_left,Function.comp_def]

end SquareFold.Alignment
