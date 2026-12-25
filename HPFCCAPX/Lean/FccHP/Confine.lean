module

public import FccHP.Span

/-! A marked path launched into a strip cannot leave it through
either of its bounding bends, even at the final step. -/
@[expose] public section
namespace FccHP.Fold.Panel
variable {w : Word} {f : Fold w} {N n i : ℕ} {z j l u : ℤ}
  {p : ℕ → Site} (a : f.Panel N)

def Inside (l u : ℤ) (x : Site) := ∃ t k, l ≤ t ∧ t ≤ u ∧ a.Pair t k x

def Confined (l u : ℤ) (n : ℕ) (p : ℕ → Site) := ∀ i < n, a.Inside l u (p i)

theorem stay (sz : -(N : ℤ) < z ∧ z < N) (sj : -(N : ℤ) < j ∧ j < N)
    (bend : a.BendRow z) (walk : f.MarkedPath n p) (lo : 2 ≤ i) (hi : i+1 < n)
    (pair : a.Pair z j (p i)) : a.Pair z j (p (i+1)) := by
  rcases a.barrier sz sj bend walk (by omega) hi pair with e|⟨e,b⟩
  · omega
  · rwa [show i+1 = n-1 by omega]

theorem confine (mz : Margin N n z) (mj : Margin N n j)
    (left : a.BendRow l) (right : a.BendRow u) (walk : f.MarkedPath n p)
    (row : l ≤ z ∧ z ≤ u) (first : a.Pair z j (p 0)) (next : a.Pair z j (p 1))
    (launch : a.Inside l u (p 2)) : a.Confined l u n p := by
  intro i hi
  induction i with
  | zero => exact ⟨z,j,row.1,row.2,first⟩
  | succ i ih =>
    by_cases e : i = 0
    · subst i; exact ⟨z,j,row.1,row.2,next⟩
    by_cases g : i = 1
    · subst i; exact launch
    obtain ⟨t,k,lo,up,pair⟩ := ih (by omega)
    obtain ⟨r,s,d,h⟩ := a.travel mz mj first walk.alternating (show i < n by omega)
    obtain ⟨rfl,rfl⟩ := a.unique pair h
    unfold Within at d
    unfold Margin at mz mj
    have mt : -(N : ℤ) < t ∧ t < N := by omega
    have mk : -(N : ℤ) < k ∧ k < N := by omega
    by_cases atL : t = l
    · subst t
      exact ⟨l,k,lo,up,a.stay mt mk left walk (by omega) hi pair⟩
    by_cases atU : t = u
    · subst t
      exact ⟨u,k,lo,up,a.stay mt mk right walk (by omega) hi pair⟩
    obtain ⟨y,b,v,c⟩ := a.move mt mk pair (walk.alternating i hi)
    unfold Within at v
    exact ⟨y,b,by omega,by omega,c⟩

theorem at_peak (mz : Margin N n z) (mj : Margin N n j)
    (peak : a.Peak z) (walk : f.MarkedPath n p) (long : 5 ≤ n)
    (start : p 0 = a.outer z j) :
    (∀ r, r < z-1 → a.BendRow r → a.BendRow (z+1) → a.Confined r z n p) ∧
    (∀ r, z+1 < r → a.BendRow r → a.BendRow (z-1) → a.Confined z r n p) := by
  have sz : -(N : ℤ)+1 < z ∧ z < (N : ℤ)-1 := by unfold Margin at mz; omega
  have sj : -(N : ℤ)+1 < j ∧ j < (N : ℤ)-1 := by unfold Margin at mj; omega
  have first : a.Pair z j (p 0) := .inr start
  have second := walk.edge 0 (by omega)
  rw [start,a.peak_mark (by omega) (by omega) peak,Finset.mem_singleton] at second
  have next : a.Pair z j (p 1) := .inl second
  rcases a.depart sz sj walk long first next with ⟨no,_,step⟩|⟨no,_,step⟩
  · refine ⟨fun _ _ _ bad => (no bad).elim,?_⟩
    intro r h bend _
    apply a.confine mz mj (.inl peak) bend walk (by omega) first next
    rcases step with e|e
    · exact ⟨z+1,j,by omega,by omega,e.symm ▸ a.down_pair _ _⟩
    · exact ⟨z+1,j-1,by omega,by omega,e.symm ▸ a.down_pair _ _⟩
  · refine ⟨?_,fun _ _ _ bad => (no bad).elim⟩
    intro r h bend _
    apply a.confine mz mj bend (.inl peak) walk (by omega) first next
    rcases step with e|e
    · exact ⟨z-1,j,by omega,by omega,e.symm ▸ a.up_pair _ _⟩
    · exact ⟨z-1,j+1,by omega,by omega,e.symm ▸ a.up_pair _ _⟩

end FccHP.Fold.Panel

namespace FccHP.Fold.Rising
open Panel
variable {w : Word} {f : Fold w} {N k n : ℕ} {x d v p q : Site} {l u : ℤ → ℤ}
  {z t j : ℤ} {path : ℕ → Site} (a : f.Rising x d v p q N k l u)

include a in
theorem apart (mz : Deep N z) (mt : Deep N t) (h : Successive l u z t) : z+2 < t := by
  have := a.toStrip.spacing (by unfold Deep at mz; unfold InRows; omega)
    (by unfold Deep at mt; unfold InRows; omega) h.left h.right h.lt
  have := a.long
  omega

theorem top_confined (mz : Deep N z) (mt : Deep N t) (h : Successive l u z t)
    (sz : Margin N n t) (sj : Margin N n j) (walk : f.MarkedPath n path) (long : 5 ≤ n)
    (start : path 0 = a.slab.top.outer t j) : a.slab.top.Confined (z+1) t n path := by
  have pk := (a.toStrip.peaks (by unfold Deep at mt; omega) h.right).1
  have gap := a.apart mz mt h
  exact (a.slab.top.at_peak sz sj pk walk long start).1 _ (by omega)
    (.inr (a.before_after mz h.left).2) (.inr (a.before_after mt h.right).2)

theorem bottom_confined (mz : Deep N z) (mt : Deep N t) (h : Successive l u z t)
    (sz : Margin N n z) (sj : Margin N n j) (walk : f.MarkedPath n path) (long : 5 ≤ n)
    (start : path 0 = a.slab.bottom.outer z j) : a.slab.bottom.Confined z (t-1) n path := by
  have pk := (a.toStrip.peaks (by unfold Deep at mz; omega) h.left).2
  have gap := a.apart mz mt h
  exact (a.slab.bottom.at_peak sz sj pk walk long start).2 _ (by omega)
    (.inr (a.before_after mt h.right).1) (.inr (a.before_after mz h.left).1)

end FccHP.Fold.Rising
