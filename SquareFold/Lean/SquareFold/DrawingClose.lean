module

public import SquareFold.DrawingTrail

/-! Close every face with any positive odd number of steps. The two
vertical caps use just the reserved rays. -/
@[expose] public section
namespace SquareFold.Drawing
open SquareHP Rung

variable {f : ℕ} {c : ℤ}

def Fill.flip (p : Fill f c) (v : valid f) : Fill (Replay.flip f) c where
  toTrail := p.toTrail.reverse.mirror
  start := by
    change reflect (p.path (c-0)) = _
    rw [sub_zero,p.finish,(flip_rules v).2.1]
  finish := by
    change reflect (p.path (c-c)) = _
    rw [sub_self,p.start,(flip_rules v).2.2.1]
  inside i l u := (flip_rules v).2.2.2 _ |>.mpr (p.inside (c-i) (by omega) (by omega))

def rot (p : Site) : Site := (-p.2,p.1)

theorem rot_inj : Function.Injective rot := by
  intro x y e
  simp only [rot,Prod.mk.injEq] at e
  exact Prod.ext e.2 (by omega)

theorem rot_step {p q : Site} (a : Adj p q) : Adj (rot p) (rot q) := by
  rw [Fan.adj_iff] at a ⊢
  simp only [rot]
  omega

def westCap (hc : 0 < c) (oc : c%2=1) : Fill 6 c where
  path i := rot (arch c i)
  len := hc.le
  unique _ _ _ _ _ _ h := arch_inj _ (rot_inj h)
  step i _ _ := rot_step (arch_step oc i)
  start := by rw [arch_start hc]; rfl
  finish := by rw [arch_finish hc]; rfl
  inside i l u := by
    have a := arch_high l u
    have b : 0 ≤ (arch c i).1 := by unfold arch; split <;> simp
    simp only [free,rot,↓reduceIte]
    omega

def close (f : ℕ) (hc : 0 < c) (oc : c%2=1) : Fill f c :=
  if h : f = 6 then h.symm ▸ westCap hc oc
  else if g : f = 7 then g.symm ▸ (show Fill 7 c from (westCap hc oc).flip (Or.inr (Or.inl rfl)))
  else
    { path := arch c
      len := hc.le
      unique := fun _ _ _ _ _ _ eq => arch_inj _ eq
      step := fun i _ _ => arch_step oc i
      start := by rw [arch_start hc,left,ite_eq_right g]
      finish := by rw [arch_finish hc,right,ite_eq_right h]
      inside := fun _ l u => by rw [free,ite_eq_right h,ite_eq_right g]; exact Or.inl (arch_high l u) }

end SquareFold.Drawing
