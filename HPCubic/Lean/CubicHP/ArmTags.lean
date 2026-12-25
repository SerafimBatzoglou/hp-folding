module

public import CubicHP.LocalAssembly

/-! The credit carried by an emitted marker. A double is described
by its strip size and whether two ordinary intervals were reserved.
A direct credit occupies an ordinary interval. -/
@[expose] public section
namespace CubicHP.Ratio.Arm

inductive Tag where
  | quiet (direct : Bool)
  | single (contacts : ℕ)
  | double (height : ℕ) (cheap : Bool)
  deriving DecidableEq, Repr

namespace Tag

def active : Tag → Bool
  | .quiet _ => false
  | _ => true

def two : Tag → Bool
  | .double _ _ => true
  | _ => false

def spare : Tag → Bool
  | .double _ c => c
  | _ => false

def credit : Tag → ℕ
  | .quiet c => if c then 1 else 0
  | .single c => c
  | .double h _ => 3*h

def fee : Tag → ℕ
  | .double _ c => if c then 8 else 16
  | _ => 0

def net (x : Tag) := x.credit - x.fee

/-- A lower bound on the number of distinct secondary H's in the tag. -/
def need : Tag → ℕ
  | .double h _ => h+4
  | x => (x.credit+1)/2

def guard : Tag → Bool
  | .double h _ => decide (18 ≤ h)
  | _ => false

def Fits (d : ℕ) : Tag → Prop
  | .quiet _ => True
  | .single c => c ≤ 62 ∧ (d = 2 ∨ c ≤ 8)
  | .double h _ => d = 2 ∧ 8 ≤ h

variable {x : Tag} {d : ℕ}

theorem two_active (h : x.two) : x.active := by cases x <;> simp_all [two,active]

theorem spare_two (h : x.spare) : x.two := by cases x <;> simp_all [spare,two]

theorem rank (h : x.Fits d) (a : x.two) : d = 2 := by
  cases x <;> simp_all [two,Fits]

theorem short (h : x.Fits d) (a : d ≠ 2) : x.credit ≤ 8 := by
  cases x <;> simp only [Fits,credit] at *
  · split <;> omega
  all_goals omega

theorem unprotected (h : x.Fits d) (a : x.guard = false) : x.credit ≤ 62 := by
  cases x <;> simp [Fits,guard,credit] at *
  · split <;> omega
  all_goals omega

theorem heavy (a : x.guard) : 22 ≤ x.need := by
  cases x <;> simp [guard,need] at *
  omega

theorem light (h : x.Fits d) (a : x.need < 12) : x.credit ≤ 2*x.need := by
  cases x <;> simp only [Fits,need] at *
  · omega
  · omega
  · omega

theorem split_fee (a : x.Fits d) : x.net + x.fee = x.credit := by
  cases x <;> simp [Fits,net,credit,fee] at *
  split <;> omega

end Tag

abbrev Tags := List Tag

def read (xs : Tags) (i : ℕ) := xs[i]?.getD (.quiet false)
def total (f : Tag → ℕ) (xs : Tags) := (xs.map f).sum

theorem total_append (f : Tag → ℕ) (xs ys : Tags) :
    total f (xs ++ ys) = total f xs + total f ys := by simp [total]

theorem read_out {xs : Tags} {i : ℕ} (h : xs.length ≤ i) : read xs i = .quiet false := by
  simp [read,List.getElem?_eq_none h]

theorem read_left {xs : Tags} {i : ℕ} (ys : Tags) (h : i < xs.length) :
    read (xs ++ ys) i = read xs i := by simp [read,List.getElem?_append_left h]

theorem read_right {xs : Tags} {i : ℕ} (ys : Tags) (h : xs.length ≤ i) :
    read (xs ++ ys) i = read ys (i-xs.length) := by
  simp only [read,List.getElem?_append_right h]

structure Ready (s : ℕ) (xs : Tags) : Prop where
  fits : ∀ j, (read xs j).Fits ((s+j)%4)
  prev : ∀ j, (read xs j).active → 1 ≤ j ∧ (read xs (j-1)).active = false
  both : ∀ j, (read xs j).spare → 2 ≤ j ∧ (read xs (j-2)).active = false

namespace Ready

variable {xs ys : Tags} {s u : ℕ}

theorem nil (s : ℕ) : Ready s [] := by
  constructor <;> simp [read,Tag.Fits,Tag.active,Tag.spare]

theorem phase (a : Ready s xs) (h : s%4 = u%4) : Ready u xs := by
  refine ⟨fun j => ?_,a.prev,a.both⟩
  rw [show (u+j)%4 = (s+j)%4 by omega]
  exact a.fits _

theorem append (a : Ready s xs) (b : Ready u ys) (h : u%4 = (s+xs.length)%4) :
    Ready s (xs ++ ys) := by
  constructor
  · intro j
    by_cases e : j < xs.length
    · rw [read_left ys e]
      exact a.fits _
    rw [read_right ys (by omega : xs.length ≤ j),
      show (s+j)%4 = (u+(j-xs.length))%4 by omega]
    exact b.fits _
  · intro j v
    by_cases e : j < xs.length
    · rw [read_left ys e] at v
      rw [read_left ys (by omega : j-1 < xs.length)]
      exact a.prev j v
    rw [read_right ys (by omega : xs.length ≤ j)] at v
    obtain ⟨p,q⟩ := b.prev _ v
    rw [read_right ys (by omega : xs.length ≤ j-1), show j-1-xs.length = j-xs.length-1 by omega]
    exact ⟨by omega,q⟩
  · intro j v
    by_cases e : j < xs.length
    · rw [read_left ys e] at v
      rw [read_left ys (by omega : j-2 < xs.length)]
      exact a.both j v
    rw [read_right ys (by omega : xs.length ≤ j)] at v
    obtain ⟨p,q⟩ := b.both _ v
    rw [read_right ys (by omega : xs.length ≤ j-2), show j-2-xs.length = j-xs.length-2 by omega]
    exact ⟨by omega,q⟩

theorem left (a : Ready s (xs ++ ys)) : Ready s xs := by
  constructor
  · intro j
    rcases lt_or_ge j xs.length with b|b
    · rw [← read_left ys b]
      exact a.fits _
    rw [read_out b]
    trivial
  · intro j h
    rcases lt_or_ge j xs.length with b|b
    · rw [← read_left ys b] at h
      rw [← read_left ys (by omega : j-1 < xs.length)]
      exact a.prev _ h
    simp [read_out b,Tag.active] at h
  · intro j h
    rcases lt_or_ge j xs.length with b|b
    · rw [← read_left ys b] at h
      rw [← read_left ys (by omega : j-2 < xs.length)]
      exact a.both _ h
    simp [read_out b,Tag.spare] at h

theorem quiet (s : ℕ) (d : Bool) : Ready s [.quiet d] := by
  constructor <;> intro j <;> cases j <;> simp [read,Tag.Fits,Tag.active,Tag.spare]

theorem two {x : Tag} (d : Bool) (f : x.Fits ((s+1)%4)) (h : x.spare = false) :
    Ready s [.quiet d,x] := by
  constructor <;> intro j <;> match j with
  | 0 | _+2 => simp [read,Tag.Fits,Tag.active,Tag.spare]
  | 1 => simp [read,f,h,Tag.active]

theorem three {x : Tag} (d e : Bool) (f : x.Fits ((s+2)%4)) :
    Ready s [.quiet d,.quiet e,x] := by
  constructor <;> intro j <;> match j with
  | 0 | 1 | _+3 => simp [read,Tag.Fits,Tag.active,Tag.spare]
  | 2 => simp [read,f,Tag.active]

end Ready
end CubicHP.Ratio.Arm
