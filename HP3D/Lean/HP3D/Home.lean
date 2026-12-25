module

public import HP3D.Regroup

/-! Only a visitor from the previous level can compete with a local
claim. Resolve exactly those conflicts with a vacancy condition. -/
@[expose] public section
namespace HP3D.Lower.Patch
open Grid FccHP Finset
open scoped Classical
noncomputable section

open Tier Mode

theorem linear_at {p : Path} (v : linear p) (i : ℕ) : p i = p 0 + ((i:ℤ),0) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [v,ih,add_assoc]
    simp [Prod.mk_add_mk]

namespace Line
variable (w : Line)

def home (i : ℕ) (x : ℤ) (t : Tier) :=
  (t = center ∧ x = (i:ℤ)-1 ∧ i ≤ w.n) ∨
  (t ≠ center ∧ i < w.n ∧ ((x = i ∧ w.localUse i t) ∨ (x = w.loan i ∧ w.spare i)))

def free (j : ℕ) (t : Tier) :=
  ¬w.localUse j t ∧ ∀ i, w.spare i → w.loan i ≠ j

def sideClear :=
  ∀ i, i+1 < w.n → (w.mode (i+1) = over ∨ w.mode (i+1) = lifted) → w.mode i = stay

variable {w} {i j : ℕ} {x : ℤ} {t : Tier} {p : Path} {q : Token}

theorem home_same (g : w.home i x t) (h : w.home j x t) : i = j := by
  rcases g with ⟨e,r,_⟩|⟨e,l,u⟩ <;> rcases h with ⟨d,s,_⟩|⟨d,k,v⟩
  · omega
  · contradiction
  · contradiction
  rcases u with ⟨f,b⟩|⟨f,_,r,z⟩ <;> rcases v with ⟨c,a⟩|⟨c,_,s,y⟩
  · omega
  · obtain ⟨v,m⟩ := main_pos l b
    have := w.alloc.available j s y i v (c.symm.trans f)
    omega
  · obtain ⟨v,m⟩ := main_pos k a
    have := w.alloc.available i r z j v (f.symm.trans c)
    omega
  exact w.alloc.unique i r z j s y (f.symm.trans c)

theorem free_clear (g : w.free j t) (d : t ≠ center) (h : w.home i j t) : False := by
  rcases (h.resolve_left (fun q => d q.1)).2.2 with ⟨e,b⟩|⟨e,b⟩
  · rw [show j=i by omega] at g
    exact g.1 b
  exact g.2 i b e.symm

theorem abroad_one {u : ℤ} (e : w.abroad i u t) : u = 0 ∨ u = -1 :=
  e.2.imp And.left And.left

theorem side_before (c : w.sideClear) (l : j < w.n) (h : w.abroad j (-1) t)
    (e : j = i+1) : w.mode i = stay := by
  subst j
  exact c i l ((h.2.resolve_left (by simp)).2.imp_right And.left).symm

theorem away_same {u v : ℤ} (c : w.sideClear) (l : i < w.n) (r : j < w.n)
    (b : w.abroad i u t) (d : w.abroad j v t) (e : (i:ℤ)+u = (j:ℤ)+v) : i = j := by
  rcases abroad_one b with rfl|rfl <;> rcases abroad_one d with rfl|rfl
  · omega
  · exact (b.1 (side_before c r d (by omega))).elim
  · exact (d.1 (side_before c l b (by omega))).elim
  omega

theorem parts (v : linear p) (e : w.Wants p i q) :
    (∃ x t, q = (p 0+(x,0),t) ∧ w.home i x t) ∨
    (∃ x t, q = (p i+(x,1),t) ∧ t ≠ center ∧ i < w.n ∧ w.abroad i x t) := by
  cases e with
  | station l =>
    refine .inl ⟨(i:ℤ)-1,center,?_,.inl ⟨rfl,rfl,l⟩⟩
    rw [linear_at v i,add_assoc]
    simp [Prod.mk_add_mk,sub_eq_add_neg]
  | main l g b =>
    exact .inl ⟨i,_,by rw [linear_at v i],.inr ⟨g,l,.inl ⟨rfl,b⟩⟩⟩
  | loaned l g b =>
    refine .inl ⟨w.loan i,_,?_,.inr ⟨g,l,.inr ⟨rfl,b⟩⟩⟩
    rw [linear_at v i,add_assoc]
    simp [Prod.mk_add_mk]
  | guest l g b => exact .inr ⟨_,_,rfl,g,l,b⟩

end Line
end
end HP3D.Lower.Patch
