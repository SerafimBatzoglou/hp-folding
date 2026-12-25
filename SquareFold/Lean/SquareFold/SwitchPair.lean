module

public import SquareFold.SwitchRun

/-! Resolve the saving at each double mark once, then compare the
two possible end insertions. This gives the run-pair inequality
without averaging over the two tie priorities. -/
@[expose] public section
namespace SquareFold.Alignment

def sideSaving (u : Bool) (A B : List Bool) :=
  tally (A.zipIdx 1) fun x => savings u x.2 B 0

def rebate (u : Bool) (A B : List Bool) :=
  tally (A.zipIdx 1) fun x => tally (B.zipIdx 1) fun y =>
    if supplies u x.2 y.2 then (if x.1 then 1 else 0) else (if y.1 then 1 else 0)

def recovery (u f g : Bool) (v w : ℕ) : ℤ :=
  if supplies u v w then (if f then (if g then 2 else 1) else 0)
  else (if g then (if f then 2 else 1) else 0)

theorem final_rank {A : List Bool} (h : 0 < A.length) :
    ∃ x ∈ A.zipIdx 1, x.2=A.length := by
  have e : A.length-1 < (A.zipIdx 1).length := by rw [List.length_zipIdx]; omega
  exact ⟨_,List.getElem_mem e,by rw [List.getElem_zipIdx]; simp only; omega⟩

theorem final_saving (u : Bool) {A : List Bool} (h : 0 < A.length) (B : List Bool) :
    savings u A.length B 0 ≤ sideSaving u A B := by
  obtain ⟨x,m,e⟩ := final_rank h
  have pos : ∀ z ∈ A.zipIdx 1, 0 ≤ savings u z.2 B 0 :=
    fun _ _ => tally_lower fun _ _ => saved_nonneg _ _ _ _
  rw [← e]
  exact tally_at pos m

theorem no_reuse (u : Bool) (A B : List Bool) :
    rebate u A B = sideSaving u A B + sideSaving (!u) B A := by
  unfold sideSaving savings
  rw [tally_swap (B.zipIdx 1) (A.zipIdx 1)
    (fun y x => saved (!u) x.1 y.2 x.2),← tally_add]
  unfold rebate
  congr 1
  funext x
  rw [← tally_add]
  congr 1
  funext y
  exact (discount u x.1 y.1 x.2 y.2).symm

def shared (f g : Bool) : ℤ := if f && g then 1 else 0

theorem recovery_credit (u f g : Bool) (v w : ℕ) :
    credit u f v w + credit (!u) g w v + shared f g = recovery u f g v w := by
  have := win_flip u v w
  have := win_cases u v w
  unfold credit recovery
  simp only [← win_iff]
  cases f <;> cases g <;> simp only [shared,Bool.true_and,Bool.false_and,Bool.false_eq_true,
    ↓reduceIte] <;> split_ifs <;> omega

theorem run_pair (u f g : Bool) {A B : List Bool} (l : 0 < A.length) (r : 0 < B.length) :
    losses u f A.length B 0 + losses (!u) g B.length A 0 + shared f g ≤
      rebate u A B + recovery u f g A.length B.length := by
  have := one_flag u f l B
  have := one_flag (!u) g r A
  have := final_saving u l B
  have := final_saving (!u) r A
  have := recovery_credit u f g A.length B.length
  rw [no_reuse]
  omega

end SquareFold.Alignment
