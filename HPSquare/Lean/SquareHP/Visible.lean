module

public import SquareHP.Read

/-! A transfer principle. If every jump is across an edge whose incident
    faces touch backbone edges, an identity checked on the two sides of
    each backbone edge holds everywhere, provided it holds at infinity. -/
@[expose] public section
namespace SquareHP.Fold
open Flux
variable {w : Word} (f : Fold w)

/-- The face touches at least one unit edge of the backbone. -/
def Seen (z : Site) : Prop := ∃ t, t+1 < w.length ∧
  (z = left (f.atTime t) (f.atTime (t+1)) ∨ z = left (f.atTime (t+1)) (f.atTime t))

def Visible (F : Site → ℤ) : Prop :=
  ∀ x y, Adj x y → jump F x y ≠ 0 → f.Seen (left x y)

namespace Visible
variable {f} {F G : Site → ℤ} (a : f.Visible F)
include a

theorem combine (b : f.Visible G) (op : ℤ → ℤ → ℤ) :
    f.Visible (fun z => op (F z) (G z)) := by
  intro x y test ne
  by_cases u : jump F x y ≠ 0
  · exact a _ _ test u
  by_cases v : jump G x y ≠ 0
  · exact b _ _ test v
  simp only [jump,ne_eq,not_not,sub_eq_zero] at u v
  exact False.elim (ne (by simp only [jump,u,v,sub_self]))

theorem zero (v : Vanish F) (samples : ∀ t, t+1 < w.length → ∀ b, f.sample b F t = 0)
    (z : Site) : F z = 0 := by
  have read (x : Site) (u : f.Seen x) : F x = 0 := by
    obtain ⟨t,h,rfl|rfl⟩ := u
    · exact samples t h true
    · exact neg_eq_zero.mp (samples t h false)
  by_contra ne
  obtain ⟨r,h⟩ := v.cross_right ne
  have e : Adj (r,z.2) (r,z.2+1) := by simp [Adj,dirs,Prod.mk_sub_mk]
  have u := read _ (a _ _ e h)
  have b := read _ (a _ _ (adj_symm e) (by rwa [jump_symm,neg_ne_zero]))
  exact h (by rw [jump,u,b,sub_self])

theorem relation (b : f.Visible G) (v : Vanish F) (w' : Vanish G)
    (op : ℤ → ℤ → ℤ) (base : op 0 0 = 0)
    (samples : ∀ t, t+1 < w.length → ∀ c, op (f.sample c F t) (f.sample c G t) = 0)
    (flip : ∀ x y, op (-x) (-y) = 0 → op x y = 0)
    (z : Site) : op (F z) (G z) = 0 := by
  apply (a.combine b op).zero (v.combine w' op base) _ z
  intro t ht c
  cases c
  · exact neg_eq_zero.mpr (flip _ _ (samples t ht false))
  · exact samples t ht true

theorem disjoint (b : f.Visible G) (v : Vanish F) (w' : Vanish G)
    (samples : ∀ t, t+1 < w.length → ∀ c, f.sample c F t ≠ 0 → f.sample c G t = 0)
    (z : Site) (inside : F z ≠ 0) : G z = 0 := by
  have e : F z * G z = 0 := by
    apply a.relation b v w' (· * ·) (by simp) _ _ z
    · intro t ht c
      by_cases h : f.sample c F t = 0
      · rw [h,zero_mul]
      · rw [samples t ht c h,mul_zero]
    · simp
  exact (mul_eq_zero.mp e).resolve_left inside

end Visible

theorem blind_flow {x y : Site} (blind : ¬f.Seen (left x y))
    {n : ℕ} (len : n < w.length) : f.flow n x y = 0 := by
  apply Finset.sum_eq_zero
  intro t ht
  have := Finset.mem_range.mp ht
  have u : ¬(f.atTime t = x ∧ f.atTime (t+1) = y) := by
    rintro ⟨rfl,rfl⟩
    exact blind ⟨t,by omega,.inl rfl⟩
  have v : ¬(f.atTime (t+1) = x ∧ f.atTime t = y) := by
    rintro ⟨rfl,rfl⟩
    exact blind ⟨t,by omega,.inr rfl⟩
  simp [toll,u,v]

def Flanked (i j : HPos w) : Prop :=
  f.Seen (left (f.pos i.val) (f.pos j.val)) ∧ f.Seen (left (f.pos j.val) (f.pos i.val))

theorem visible_winding {i j : HPos w} (a : f.graph.Adj i j) (u : f.Flanked i j) :
    f.Visible (f.winding i.val j.val) := by
  intro x y test ne
  by_contra blind
  have p : ¬(f.pos j.val = x ∧ f.pos i.val = y) := by
    rintro ⟨rfl,rfl⟩
    exact blind u.2
  have q : ¬(f.pos i.val = x ∧ f.pos j.val = y) := by
    rintro ⟨rfl,rfl⟩
    exact blind u.1
  apply ne
  rw [f.winding_jump a test,f.blind_flow blind j.val.isLt,f.blind_flow blind i.val.isLt]
  simp [toll,p,q]

theorem visible_strip {p : ℕ → HPos w} {l h : ℕ} (a : f.linked p l h)
    (u : ∀ r, l ≤ r → r < h → f.Flanked (p r) (p (r+1))) : f.Visible (f.strip p l h) := by
  intro x y test ne
  by_contra blind
  apply ne
  unfold jump strip
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_eq_zero
  intro r hr
  obtain ⟨b,c⟩ := Finset.mem_Ico.mp hr
  exact by_contra fun e => blind (f.visible_winding (a r b c) (u r b c) _ _ test e)

end SquareHP.Fold
