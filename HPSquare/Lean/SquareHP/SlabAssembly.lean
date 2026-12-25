module

public import SquareHP.SlabTables

/-! Select a single rank table and the full H and P support for each
    physical arm between the inner guard columns. -/
@[expose] public section
namespace SquareHP.Rails.Instance
open Draw Size
variable (A : Instance) (T : ℕ → Regions) (V : ℕ → Positions)
  {l i r : ℕ}

def selectTable (i : ℕ) :=
  if i ≤ 3 ∨ i = 9 ∨ i = 15 then A.plan.program.singleTable i
  else V (baseRow i) (i-baseRow i)

def selectSites (i : ℕ) :=
  if i ≤ 3 then A.plan.wallLanes i else if i = 9 ∨ i = 15 then A.bridgePath i
  else T (baseRow i) (i-baseRow i)

theorem select_program (h : Program.Block l) (a : r ≤ 4) :
    A.selectTable V (l+r) = V l r ∧ A.selectSites T (l+r) = T l r := by
  have w := base_eq (l := l) (r := r) (.inl ⟨h,a⟩)
  unfold Program.Block at h
  rw [selectTable,ite_eq_right (by omega),selectSites,ite_eq_right (by omega),
    ite_eq_right (by omega),w.1,Nat.add_sub_cancel_left]
  exact ⟨rfl,rfl⟩

namespace Assignment.Cores
variable {A T V} {P : A.Assignment} (c : P.Cores T V)
include c

theorem section_at (hi : i ≤ 20) :
    A.plan.program.Section i (A.selectTable V i) (A.selectSites T i) := by
  rcases row_cases hi with u|h|⟨l,r,h,a,rfl⟩
  · rw [selectTable,ite_eq_left (.inl u),selectSites,ite_eq_left u]
    exact A.wall_section u
  · rw [selectTable,ite_eq_left (.inr h),selectSites,ite_eq_right (by omega),ite_eq_left h]
    exact A.bridge_section h
  have w := A.select_program T V h a
  rw [w.1,w.2]
  exact c.sections l h r a

theorem slab_at (w : Board.Fits l r) {p} (u : A.selectSites T (l+r) p) :
    A.board.slab l r p := by
  rcases w with ⟨h,a⟩|⟨h,rfl⟩
  · rw [(A.select_program T V h a).2] at u
    exact c.room l h r a p u
  rw [Nat.add_zero,selectSites,ite_eq_right (by omega),ite_eq_left h] at u
  exact (A.through_bridge h).2 p u

theorem in_band {m s : ℕ} (a : Board.Fits l r) (b : Board.Fits m s) {p}
    (u : A.selectSites T (l+r) p) (v : A.selectSites T (m+s) p) : l+r = m+s := by
  have e := A.board_good.slab_equal a b (c.slab_at a u) (c.slab_at b v)
  subst m
  rcases a with ⟨h,i⟩|⟨h,i⟩ <;> rcases b with ⟨k,j⟩|⟨k,j⟩
  · rw [(A.select_program T V h i).2] at u
    rw [(A.select_program T V k j).2] at v
    rw [c.exclusive l h r i s j p u v]
  all_goals try unfold Program.Block at *
  all_goals omega

theorem higher (a : 4 ≤ i) (b : i ≤ 20) {p} (u : A.selectSites T i p) : 3 < p.2 := by
  obtain ⟨w,e⟩ := base_fit a b
  exact (c.slab_at w (p := p) (by rwa [e])).2.2.1

theorem separate {j : ℕ} (a : i ≤ 20) (b : j ≤ 20) {p}
    (u : A.selectSites T i p) (v : A.selectSites T j p) : i = j := by
  by_cases h : i ≤ 3
  · rw [selectSites,ite_eq_left h] at u
    by_cases k : j ≤ 3
    · rw [selectSites,ite_eq_left k] at v
      exact A.plan.wall_exclusive h k u v
    exact False.elim ((not_lt_of_ge (A.plan.wall_limits h u).2) (c.higher (by omega) b v))
  by_cases k : j ≤ 3
  · rw [selectSites,ite_eq_left k] at v
    exact False.elim ((not_lt_of_ge (A.plan.wall_limits k v).2) (c.higher (by omega) a u))
  obtain ⟨x,e⟩ := base_fit (by omega : 4 ≤ i) a
  obtain ⟨y,f⟩ := base_fit (by omega : 4 ≤ j) b
  exact e.symm.trans ((c.in_band x y (p := p) (by rwa [e]) (by rwa [f])).trans f)

end Assignment.Cores
end SquareHP.Rails.Instance
