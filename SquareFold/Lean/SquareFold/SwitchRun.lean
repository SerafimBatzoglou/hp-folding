module

public import SquareFold.SwitchCredit

/-! Sum the rank inequality for a fixed flag against an entire
opposite run. The intermediate credits cancel exactly. -/
@[expose] public section
namespace SquareFold.Alignment

variable {α β : Type}

def tally (L : List α) (f : α → ℤ) := (L.map f).sum

theorem tally_add (L : List α) (f g : α → ℤ) :
    tally L (fun x => f x + g x) = tally L f + tally L g := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [tally,List.map_cons,List.sum_cons] at *
    omega

theorem tally_lower {L : List α} {f : α → ℤ} (h : ∀ x ∈ L, 0 ≤ f x) :
    0 ≤ tally L f := by
  induction L with
  | nil => exact Int.le_refl _
  | cons a L ih =>
    have := h a List.mem_cons_self
    have := ih fun x i => h x (List.mem_cons_of_mem _ i)
    change 0 ≤ f a + tally L f
    omega

theorem tally_at {L : List α} {f : α → ℤ} (h : ∀ x ∈ L, 0 ≤ f x)
    {a : α} (m : a ∈ L) : f a ≤ tally L f := by
  obtain ⟨A,B,rfl⟩ := List.append_of_mem m
  have p : 0 ≤ tally A f := tally_lower fun x i => h _ (by simp [i])
  have q : 0 ≤ tally B f := tally_lower fun x i => h _ (by simp [i])
  simp only [tally,List.map_append,List.sum_append,List.map_cons,List.sum_cons] at *
  omega

theorem tally_swap (A : List α) (B : List β) (f : α → β → ℤ) :
    tally A (fun x => tally B (f x)) = tally B (fun y => tally A (fun x => f x y)) := by
  induction A with
  | nil =>
    change 0 = tally B (fun _ => 0)
    induction B with
    | nil => rfl
    | cons b B ih =>
      change 0 = 0+tally B (fun _ => 0)
      omega
  | cons a A ih =>
    change tally B (f a) + tally A (fun x => tally B (f x)) =
      tally B (fun y => f a y+tally A (fun x => f x y))
    rw [tally_add,ih]

def losses (u f : Bool) (i : ℕ) (B : List Bool) (j : ℕ) :=
  tally (B.zipIdx (j+1)) fun t => lost u f t.1 i t.2

def savings (u : Bool) (i : ℕ) (B : List Bool) (j : ℕ) :=
  tally (B.zipIdx (j+1)) fun t => saved u t.1 i t.2

theorem telescope (u f : Bool) (i : ℕ) (B : List Bool) (j : ℕ) :
    losses u f i B j + credit u f i j ≤ savings u i B j + credit u f i (j+B.length) := by
  induction B generalizing j with
  | nil => exact Int.le_refl _
  | cons b B ih =>
    have p := loss_step u f b i (j+1)
    rw [Nat.add_sub_cancel] at p
    have q := ih (j+1)
    rw [List.length_cons,show j+(B.length+1)=j+1+B.length by omega]
    simp only [losses,savings,tally,List.zipIdx_cons,List.map_cons,List.sum_cons] at q ⊢
    omega

theorem one_flag (u f : Bool) {i : ℕ} (h : 0 < i) (B : List Bool) :
    losses u f i B 0 ≤ savings u i B 0 + credit u f i B.length := by
  have e := telescope u f i B 0
  rw [credit_zero h,Nat.zero_add,Int.add_zero] at e
  exact e

end SquareFold.Alignment
