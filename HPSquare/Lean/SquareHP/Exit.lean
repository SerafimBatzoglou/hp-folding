module

public import SquareHP.Bearing

/-! First hits in either time direction. Endpoints on the boundary
    are allowed, and the entire open part stays strictly inside. -/
@[expose] public section
namespace SquareHP

theorem sup_step {p x y : Site} (h : Adj x y) :
    supDist p y ≤ supDist p x + 1 ∧ supDist p x ≤ supDist p y + 1 := by
  have := unit_cases h
  unfold supDist
  omega

namespace Fold
variable {w : Word} (f : Fold w) {a b : ℕ} {r : ℤ}

theorem point_budget {t : ℕ} (u : a ≤ t) (v : t ≤ b) (len : b < w.length) :
    Box.dist (f.atTime a) (f.atTime t) + Box.dist (f.atTime t) (f.atTime b) ≤
      ((b-a : ℕ) : ℤ) := by
  have := f.time_distance u (v.trans_lt len)
  have := f.time_distance v len
  omega

theorem first_out (le : a ≤ b) (len : b < w.length) (pos : 0 < r)
    (far : r < supDist (f.atTime a) (f.atTime b)) :
    ∃ t, a < t ∧ t < b ∧ supDist (f.atTime a) (f.atTime t) = r ∧
      ∀ i, a ≤ i → i < t → supDist (f.atTime a) (f.atTime i) < r := by
  let d (i : ℕ) := supDist (f.atTime a) (f.atTime i)
  let S := (Finset.Icc a b).filter (fun i => r ≤ d i)
  have n : S.Nonempty := ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le,le_rfl⟩,far.le⟩⟩
  let t := S.min' n
  obtain ⟨m,dt⟩ := Finset.mem_filter.mp (S.min'_mem n)
  have h : a ≤ t ∧ t ≤ b := Finset.mem_Icc.mp m
  have da : d a = 0 := by simp [d,supDist]
  have lt : a < t := lt_of_le_of_ne h.1 (by
    intro eq
    have g : r ≤ d t := dt
    rw [← eq,da] at g
    omega)
  have early (i : ℕ) (u : a ≤ i) (v : i < t) : d i < r := by
    by_contra! bad
    have m : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨u,by omega⟩,bad⟩
    exact v.not_ge (S.min'_le i m)
  have fwd : d t ≤ d (t-1) + 1 := by
    have g := (sup_step (p := f.atTime a)
      (f.step_time (by omega : t-1+1 < w.length))).1
    rw [show t-1+1 = t by omega] at g
    exact g
  have eq : d t = r := le_antisymm (by have := early (t-1) (by omega) (by omega); omega) dt
  exact ⟨t,lt,lt_of_le_of_ne h.2 (fun e => by rw [e] at eq; exact far.ne eq.symm),eq,early⟩

theorem last_in (le : a ≤ b) (len : b < w.length) (pos : 0 < r)
    (far : r < supDist (f.atTime b) (f.atTime a)) :
    ∃ t, a < t ∧ t < b ∧ supDist (f.atTime b) (f.atTime t) = r ∧
      ∀ i, t < i → i ≤ b → supDist (f.atTime b) (f.atTime i) < r := by
  let d (i : ℕ) := supDist (f.atTime b) (f.atTime i)
  let S := (Finset.Icc a b).filter (fun i => r ≤ d i)
  have n : S.Nonempty := ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl,le⟩,far.le⟩⟩
  let t := S.max' n
  obtain ⟨m,dt⟩ := Finset.mem_filter.mp (S.max'_mem n)
  have h : a ≤ t ∧ t ≤ b := Finset.mem_Icc.mp m
  have db : d b = 0 := by simp [d,supDist]
  have lt : t < b := lt_of_le_of_ne h.2 (by
    intro eq
    have g : r ≤ d t := dt
    rw [eq,db] at g
    omega)
  have late (i : ℕ) (u : t < i) (v : i ≤ b) : d i < r := by
    by_contra! bad
    have m : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,v⟩,bad⟩
    exact u.not_ge (S.le_max' i m)
  have back : d t ≤ d (t+1) + 1 :=
    (sup_step (p := f.atTime b) (f.step_time (by omega : t+1 < w.length))).2
  have eq : d t = r := le_antisymm (by have := late (t+1) (by omega) (by omega); omega) dt
  exact ⟨t,lt_of_le_of_ne h.1 (fun e => by rw [← e] at eq; exact far.ne eq.symm),lt,eq,late⟩

end Fold
end SquareHP
