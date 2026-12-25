module
public import TriAPX.ReleaseTail

/-! Join the approach to the row pairs and select a path of the
exact required length, using one optional step to control parity. -/
@[expose] public section
namespace TriAPX.Thin

structure Fit (e H W len : ℤ) where
  path : Route
  first : path.start = (-e,0)
  last : path.finish = (e,0)
  length : path.len = len
  sites : ∀ z, path.visits z →
    -e-1 ≤ z.1 ∧ z.1 ≤ e+W ∧ 0 ≤ z.2 ∧ z.2 ≤ H ∧ (z.2 = 0 → z.1 = -e ∨ z.1 = e)

variable {e H W len b u : ℤ} {n : ℕ}

theorem corner (P : Tail e W n u) (p : 0 < e) (q : 2 ≤ 2*(n : ℤ)) (l : 0 ≤ b) (r : b ≤ 1) :
    (approach e (2*n) b p q l r).Meets P.path := by
  refine ⟨(approach_ends p q l r).2.trans P.first.symm,?_⟩
  intro z a t
  obtain ⟨_,v,_,_,_,g⟩ := approach_sites a
  have m := le_antisymm v (P.sites z t).1
  rw [(approach_ends p q l r).2]
  exact Prod.ext m (g m)

def join (P : Tail e W n u) (p : 0 < e) (q : 2 ≤ 2*(n : ℤ)) (wide : 0 ≤ W)
    (l : 0 ≤ b) (r : b ≤ 1) :
    Fit e (2*n) W (2*e+2*(2*(n : ℤ))+2*u+b) where
  path := (approach e (2*n) b p q l r).append _ (corner P p q l r)
  first := by rw [Route.append_start,(approach_ends p q l r).1]
  last := by rw [Route.append_finish,P.last]
  length := by
    change 2*(n : ℤ)+b+2*e+P.path.len = _
    rw [P.length]
    omega
  sites z m := by
    rw [Route.append_visits] at m
    rcases m with m|m
    · have := approach_sites m
      omega
    have := P.sites z m
    omega

def exactLength (p : 0 < e) (q : 2 ≤ H) (even : H%2 = 0) (wide : 0 ≤ W)
    (low : 2*e+2*H ≤ len) (high : len ≤ 2*e+2*H+H*W) : Fit e H W len := by
  let n := (H/2).toNat
  let t := len-(2*e+2*H)
  have h : H = 2*(n : ℤ) := by unfold n; omega
  have m : H*W = 2*((n : ℤ)*W) := by rw [h,mul_assoc]
  let P := Tail.build e wide n (t/2) (by unfold t; omega) (by unfold t; omega)
  have L : 2*e+2*(2*(n : ℤ))+2*(t/2)+t%2 = len := by unfold t; omega
  exact h.symm ▸ L ▸ join P p (by omega) wide (b := t%2) (by omega) (by omega)

end TriAPX.Thin
