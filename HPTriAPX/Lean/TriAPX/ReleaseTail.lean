module
public import TriAPX.ReleaseRow

/-! Spend u units of horizontal width over n pairs, each of capacity W.
Each unit of width contributes two steps. -/
@[expose] public section
namespace TriAPX.Thin

structure Tail (e W : ℤ) (n : ℕ) (u : ℤ) where
  path : Route
  first : path.start = (e,2*(n : ℤ))
  last : path.finish = (e,0)
  length : path.len = 2*(n : ℤ)+2*u
  sites : ∀ z, path.visits z →
    e ≤ z.1 ∧ z.1 ≤ e+W ∧ 0 ≤ z.2 ∧ z.2 ≤ 2*(n : ℤ) ∧ (z.2 = 0 → z.1 = e)

namespace Tail
variable {e W u w : ℤ} {n : ℕ}

def zero (e : ℤ) (wide : 0 ≤ W) : Tail e W 0 0 where
  path := ⟨0,fun _ => (e,0),le_rfl,by intros; omega,by intros; omega⟩
  first := by simp [Route.start]
  last := rfl
  length := by simp
  sites := by
    rintro z ⟨i,_,_,rfl⟩
    simp [wide]

section
variable (P : Tail e W n u) (a : 0 ≤ w)

theorem meet : (pair e (2*n) w a).Meets P.path := by
  refine ⟨(pair_ends _ _ a).2.trans P.first.symm,?_⟩
  intro z m t
  obtain ⟨_,_,l,_,q⟩ := pair_sites m
  have g := le_antisymm (P.sites z t).2.2.2.1 l
  rw [(pair_ends _ _ a).2]
  exact Prod.ext (q g) g

def more (r : w ≤ W) : Tail e W (n+1) (u+w) where
  path := (pair e (2*n) w a).append P.path (P.meet a)
  first := by
    rw [Route.append_start,(pair_ends _ _ a).1]
    simp [mul_add]
  last := by rw [Route.append_finish,P.last]
  length := by
    change 2*w+2+P.path.len = _
    rw [P.length]
    omega
  sites z m := by
    rw [Route.append_visits] at m
    rcases m with m|m
    · obtain ⟨_,_,_,_,_⟩ := pair_sites m
      omega
    obtain ⟨_,_,_,_,_⟩ := P.sites z m
    omega

end

def build (e : ℤ) (wide : 0 ≤ W) : (n : ℕ) → (u : ℤ) → 0 ≤ u → u ≤ (n : ℤ)*W → Tail e W n u
  | 0, u, l, r => by
    simp only [Nat.cast_zero,zero_mul] at r
    obtain rfl := le_antisymm r l
    exact zero e wide
  | n+1, u, l, r => by
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul] at r
    let w := min W u
    have h := build e wide n (u-w) (by unfold w; omega)
      (by have := mul_nonneg (show 0 ≤ (n : ℤ) by omega) wide; unfold w; omega)
    exact (show u-w+w = u by omega) ▸ h.more (le_min wide l) (min_le_left _ _)

end Tail
end TriAPX.Thin
