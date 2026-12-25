module

public import SquareFold.DrawingStack

/-! Rung and marked contact on the first cap. Either direction
around the padded circle must skip at least one site. -/
@[expose] public section
namespace SquareFold.Drawing.Opening
open SquareHP Rung
open Rung.Layer (point)

variable {f k : ℕ} {a R : ℤ} {M : ℤ → Prop}

def single (ha : 0 < a) (oa : a%2=1) : Opening 3 a where
  path i := down (arch a i)
  len := ha.le
  unique _ _ _ _ _ _ h := arch_inj _ (down_inj h)
  step i _ _ := down_adj (arch_step oa i)
  start := by rw [arch_start ha]; rfl
  finish := by rw [arch_finish ha]; rfl
  outside i l u h := by
    have high := arch_high l u
    have low := above _ h
    change 0 ≤ -(arch a i).2 at low
    omega

theorem anchor (o : Opening f a) (ha : 1 < a) (hr : 1 < R) (x : M 0) (y : M R) :
    o.Earn R M (0,R) := by
  refine ⟨Or.inl rfl,le_rfl,le_rfl,?_,hr,?_,x,y,?_⟩
  all_goals dsimp only
  all_goals try omega
  rw [atOuter,ite_eq_left rfl,atOuter,ite_eq_right (by omega),show R+a-R=a by omega,
    o.start,o.finish]
  exact rung f

theorem cap_pair (a : ℤ) (h : 5 ≤ a) : Adj (arch a (a-1)) (arch a 1) := by
  rw [arch,ite_eq_right (by omega),arch,ite_eq_left (by omega),Fan.adj_iff]
  omega

/-- Zero or one outside contact. -/
def Bonus (a i j : ℤ) (M : ℤ → Prop) (k : ℕ) :=
  k = 0 ∨ (k = 1 ∧ 5 ≤ a ∧ M i ∧ M j)

theorem marked {ha : 0 < a} {oa : a%2=1} (hr : 0 < R) (h : 5 ≤ a)
    (x : M (R+1)) (y : M (R+a-1)) :
    (single ha oa).Earn R M (R+1,R+a-1) := by
  refine ⟨?_,?_,?_,?_,?_,?_,x,y,?_⟩
  all_goals dsimp only
  all_goals try omega
  rw [atOuter,ite_eq_right (by omega),atOuter,ite_eq_right (by omega),
    show R+a-(R+1)=a-1 by omega,show R+a-(R+a-1)=1 by omega]
  exact down_adj (cap_pair a h)

theorem single_pays (ha : 0 < a) (oa : a%2=1) (hr : 0 < R)
    (x : M 0) (y : M R) (bonus : Bonus a (R+1) (R+a-1) M k) :
    (single ha oa).Pays R M (point a * point R + k) := by
  unfold point
  by_cases h : 1 < a ∧ 1 < R
  · rw [ite_eq_left h.1,ite_eq_left h.2]
    have e := (single ha oa).anchor h.1 h.2 x y
    rcases bonus with rfl|⟨rfl,q,u,v⟩
    · exact ⟨{(0,R)},by simp,by simpa using e⟩
    refine ⟨{(0,R),(R+1,R+a-1)},?_,?_⟩
    · rw [Finset.card_pair (by simp; omega)]
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rintro _ (rfl|rfl)
    · exact e
    exact marked hr q u v
  have z : (if 1 < a then 1 else 0) * (if 1 < R then 1 else 0) = (0 : ℕ) := by
    split_ifs <;> first | rfl | omega
  rw [z,zero_add]
  rcases bonus with rfl|⟨rfl,q,u,v⟩
  · exact ⟨∅,le_rfl,by simp⟩
  exact ⟨{(R+1,R+a-1)},by simp,by simpa using (marked (ha := ha) (oa := oa) hr q u v)⟩

end SquareFold.Drawing.Opening
