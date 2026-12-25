module

public import HP3D.MoreEdges

/-! Vertical claims connect forced skips. A single successor on both
rows also gives an edge between moved H sites. -/
@[expose] public section
namespace HP3D.Lower.Slide
open Grid FccHP Finset Profile
open scoped Classical
noncomputable section

def deep (s : Slide) (i : Ix) :=
  6 ≤ i.1 ∧ i.1+6 < 2*s.N ∧ s.t+3 ≤ i.2 ∧ i.2+(s.t+3) < s.w

def nextZ (i : Ix) : Ix := (target i.1,i.2)

def tower (s : Slide) (a : Gaps) (r : ℕ) (d : Bool) := s.grid.filter fun i =>
  s.deep i ∧ s.forced a r d i ∧ s.forced a r d (nextZ i)

def upright (s : Slide) (a : Gaps) (r : ℕ) := edgeClaims (s.tower a r false) old (old ∘ nextZ)
def outside (s : Slide) (a : Gaps) (r : ℕ) := edgeClaims (s.tower a r true) moved (moved ∘ nextZ)

def refunds (s : Slide) (a : Gaps) (r : ℕ) :=
  edgeClaims ((s.winners a r).filter fun i => upper i ∈ s.deleted a r) old upper

variable {s : Slide} {i : Ix} {a : Gaps} {r : ℕ} {d : Bool}

theorem deep_ok (b : s.deep i) : s.interior i := by
  unfold interior; unfold deep at b; omega

theorem nextZ_ok (b : s.deep i) : s.interior (nextZ i) := by
  have e := (s.target_ok (active_ok (deep_ok b))).2.1
  have := face i.1
  unfold deep at b
  simp only [targetZ,level,side] at e
  simp only [interior,nextZ]; omega

theorem straight (v : s.interior i) :
    Adj (old i) (old (nextZ i)) ∧ Adj (moved i) (moved (nextZ i)) := by
  obtain ⟨_,e,c,_⟩ := s.target_ok (active_ok v)
  change Step _ _ ∧ Step _ _
  simp only [nextZ,c,e,targetZ,later,tip,step_delta,px,py,pz,sub_self,show ∀ x y : ℤ, x-y-x = -y by intros; omega]
  rcases face i.1 with f|f <;> rw [f] <;> decide

theorem tower_mem (h : i ∈ s.tower a r d) :
    s.deep i ∧ s.forced a r d i ∧ s.forced a r d (nextZ i) := (mem_filter.mp h).2

theorem tower_direct {f : Ix → Site} {D : Finset Site} (inj : Function.Injective f)
    (p : ∀ i ∈ s.tower a r d, f i ∈ D ∧ f (nextZ i) ∈ D ∧ Adj (f i) (f (nextZ i))) :
    Directed (edgeClaims (s.tower a r d) f (f ∘ nextZ)) D := by
  apply directed_image p
  intro i b j c u v
  have hj := (s.target_ok (active_ok (deep_ok (tower_mem c).1)))
  have hi := (s.target_ok (active_ok (deep_ok (tower_mem b).1)))
  have z : i.1 = target j.1 := congrArg Prod.fst (inj u)
  have y : target i.1 = j.1 := congrArg Prod.fst (inj v)
  have w := hi.2.1
  rw [y,targetZ,z,hj.2.1,hj.2.2.1,targetZ] at w
  have := side_ne (face j.1)
  omega

theorem vertical_old (h : r+s.len ≤ a.length) : Directed (s.upright a r) (s.deleted a r) := by
  apply tower_direct old_inj
  intro i l
  obtain ⟨b,p,q⟩ := tower_mem l
  exact ⟨forced_deleted h (deep_ok b) p,forced_deleted h (nextZ_ok b) q,(straight (deep_ok b)).1⟩

theorem vertical_moved {B : Finset Site} (h : r+s.len ≤ a.length)
    (u : ∀ k ≤ s.last, s.checked a r k B) :
    Directed (s.outside a r) (B \ s.plane) := by
  apply tower_direct moved_inj
  intro i l
  obtain ⟨b,p,q⟩ := tower_mem l
  exact ⟨forced_moved h u (deep_ok b) p,forced_moved h u (nextZ_ok b) q,(straight (deep_ok b)).2⟩

theorem separate_vertical (s : Slide) (a : Gaps) (r : ℕ) :
    Separate (s.refunds a r) (s.upright a r) := by
  apply separate_claims
  intro i _ j _
  have := side_ne (face i.1)
  constructor
  · intro p q
    have l : (i.2:ℤ) = j.2 := congrFun (site_injective p) 0
    have w : (i.2:ℤ)-side (color i.1) = j.2 := congrFun (site_injective q) 0
    omega
  intro p q
  have l : (i.2:ℤ)-side (color i.1) = j.2 := congrFun (site_injective p) 0
  have w : (i.2:ℤ) = j.2 := congrFun (site_injective q) 0
  omega

end
end HP3D.Lower.Slide
