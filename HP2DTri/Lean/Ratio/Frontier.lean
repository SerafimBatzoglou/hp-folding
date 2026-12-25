module
public import Ratio.Components

/-! A shorter component certificate. For each h retain pairs (D,J)
that dominate every possible partition, with smaller D and larger J. -/
@[expose] public section
namespace Ratio

abbrev Costs := List (ℕ × ℤ)
abbrev Table := ℕ → Costs

def covers (row : Costs) (d : ℕ) (j : ℤ) : Bool :=
  row.any fun a => a.1 ≤ d && j ≤ a.2

theorem covers_iff {row : Costs} {d : ℕ} {j : ℤ} :
    covers row d j ↔ ∃ a ∈ row, a.1 ≤ d ∧ j ≤ a.2 := by
  simp [covers]

def checkRow (T : Table) (h : ℕ) : Bool :=
  (List.range h).all fun i =>
    (T (h - (i+1))).all fun a =>
      covers (T h) (lineCost (i+1) + a.1) (allowance (i+1) + a.2)

def checkTable (T : Table) (n : ℕ) : Bool :=
  covers (T 0) 0 0 && (List.range (n+1)).all (checkRow T)

theorem table_sound {T : Table} {n : ℕ} (ok : checkTable T n)
    (ts : List ℕ) (pos : ∀ t ∈ ts, 0 < t) (bound : ts.sum ≤ n) :
    covers (T ts.sum) (priceSum ts) (allowanceSum ts) := by
  obtain ⟨base,step⟩ := Bool.and_eq_true_iff.mp ok
  induction ts with
  | nil => simpa [priceSum,allowanceSum] using base
  | cons t ts ih =>
    have tp := pos _ List.mem_cons_self
    rw [List.sum_cons] at bound ⊢
    have a := ih (fun u m => pos _ (List.mem_cons_of_mem _ m)) (by omega)
    obtain ⟨q,mem,d,j⟩ := covers_iff.mp a
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero tp.ne'
    have b : checkRow T (i+1+ts.sum) :=
      List.all_eq_true.mp step _ (List.mem_range.mpr (by omega))
    unfold checkRow at b
    have c := List.all_eq_true.mp b i (List.mem_range.mpr (by omega))
    rw [Nat.add_sub_cancel_left] at c
    obtain ⟨r,mr,rd,rj⟩ := covers_iff.mp (List.all_eq_true.mp c q mem)
    apply covers_iff.mpr
    refine ⟨r,mr,?_,?_⟩
    · simp only [priceSum,List.map_cons,List.sum_cons]
      exact rd.trans (Nat.add_le_add_left d _)
    · simp only [allowanceSum,List.map_cons,List.sum_cons]
      exact (add_le_add_right j _).trans rj

def costTest (T : Table) (h p b : ℕ) : Bool :=
  (T h).all fun a => b ≤ a.1 || (b : ℤ) + a.2 ≤ p

theorem table_charge {T : Table} {n h p b : ℕ} (ok : checkTable T n)
    (hn : h ≤ n) (pass : costTest T h p b) : Charge h p b := by
  intro ts total pos
  obtain ⟨r,mr,d,j⟩ := covers_iff.mp (table_sound ok ts pos (total.le.trans hn))
  rw [total] at mr
  have := List.all_eq_true.mp pass r mr
  simp only [Bool.or_eq_true,decide_eq_true_eq] at this
  omega

end Ratio
