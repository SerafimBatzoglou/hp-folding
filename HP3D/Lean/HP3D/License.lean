module

public import HP3D.Available

/-! Certify the whole row plan by checking what each instruction
requires in the next row. -/
@[expose] public section
namespace HP3D.Lower.Patch
open Grid FccHP Finset
open scoped Classical
noncomputable section

open Slide Mode Tier
def Grant (s : Slide) (a : Gaps) (r : ℕ) (c : Control) (k : ℕ) (x : ℤ) :=
  s.band x ∧ ∀ t, available s a r c (target k) x t

def Released (s : Slide) (a : Gaps) (r k : ℕ) (x : ℤ) :=
  s.band x ∧ s.lookup Profile.reserved a r (target k) x = false

structure License (s : Slide) (a : Gaps) (r : ℕ) (c : Control) : Prop where
  select : Selective s a r c
  active : ∀ k x, c k x ≠ stay → s.active k
  crossOk : ∀ k x, c k x = Mode.cross → Grant s a r c k x
  overOk : ∀ k x, c k x = over → s.lookup fresh a r (target k) x ∧ Released s a r k (earlier k x)
  liftOk : ∀ k x, c k x = lifted → Released s a r k x ∧ Released s a r k (earlier k x)

variable {s : Slide} {a : Gaps} {r k i : ℕ} {c : Control} {x u : ℤ} {t : Tier}
namespace License
variable (g : License s a r c)
include g

theorem access (m : c k x ≠ stay)
    (v : (u = 0 ∧ (c k x ≠ over ∨ t = top)) ∨
      (u = -1 ∧ (c k x = lifted ∨ (c k x = over ∧ t = Tier.base)))) :
    let y := if u = 0 then x else earlier k x
    s.band y ∧ available s a r c (target k) y t := by
  rcases v with ⟨rfl,q⟩|⟨rfl,q⟩
  · simp only [ite_true]
    cases h : c k x with
    | stay => contradiction
    | cross => exact ⟨(g.crossOk k x h).1,(g.crossOk k x h).2 t⟩
    | over => exact ⟨(g.select k x (.inl h)).1,
        .inr (.inl ⟨q.resolve_left (not_not.mpr h),(g.overOk k x h).1⟩)⟩
    | lifted =>
      have z := (g.liftOk k x h).1
      exact ⟨z.1,.inl z.2⟩
  have z : Released s a r k (earlier k x) := q.elim
    (fun d => (g.liftOk k x d).2) (fun d => (g.overOk k x d.1).2)
  simp only [neg_eq_zero,one_ne_zero,ite_false]
  exact ⟨z.1,.inl z.2⟩

def board (h : r+s.len ≤ a.length) : Board s a r where
  rows := line h c
  exactData k hk := by rw [at_row h c hk]; rfl
  side _ hk := selective_side h g.select hk
  host k hk i _ u t _ e := by
    have q := e
    rw [Line.abroad,at_row h c hk] at q
    simp only [indexed,choose] at q
    split at q
    next =>
      have b := g.active _ _ q.1
      have w := g.access q.1 q.2
      obtain ⟨l,f,z,_⟩ := s.target_ok b
      obtain ⟨j,d,p⟩ := s.frame_has l w.1
      refine ⟨b,j,by rwa [sized h c l],is_free h l w.1 d p w.2,?_⟩
      simp only [pathAt,Prod.mk_add_mk,p,z,f,targetZ]
      have v := face k
      rcases Line.abroad_one e with rfl|rfl <;> rcases v with v|v <;>
        simp [earlier,v,side,axis] <;> omega
    simp at q

end License
end
end HP3D.Lower.Patch
