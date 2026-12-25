module

public import HP3D.Raised

/-! Reusable reversible detours. A detour can use an entire pair
of rays, terminate at one of their entrances, or use only their
strictly elevated parts between two given first and last P's. -/
@[expose] public section
namespace HP3D.Lower
open Grid FccHP Finset

variable {x y a b d : Cell} {s t : Set Cell} {m n : ℕ}

theorem AtBoth.of_wires (l : Wire s x y (m+1) n) (r : Wire s y x (m+1) n) :
    AtBoth m n x y s := by
  rw [show m+1 = span [m] by simp [span,body]] at l r
  exact ⟨endpoints _ (l.mono (by intro p hp; exact .inr (.inr hp)) le_rfl),
    endpoints _ (r.mono (by intro p hp; exact .inr (.inr hp)) le_rfl)⟩

theorem AtBoth.shell (l : Placed [m] s a b n {site a,site b})
    (r : Placed [m] s b a n {site b,site a})
    (i : Step x a) (j : Step y b) (ne : x ≠ y) (hx : x ∉ s) (hy : y ∉ s) :
    AtBoth (m+2) (n+2) x y s := by
  obtain ⟨v,e,f,g,_⟩ := l
  obtain ⟨u,h,k,w,_⟩ := r
  have p := enter_exit (show Wire s a b (span [m]) n from ⟨v,e,f,g⟩) i j.symm ne hx hy
  have q := enter_exit (show Wire s b a (span [m]) n from ⟨u,h,k,w⟩) j i.symm ne.symm hy hx
  rw [show span [m]+2 = span [m+2] by simp [span,body]] at p q
  exact ⟨endpoints _ p,endpoints _ q⟩

theorem AtBoth.via (i : Step x a) (j : Step y a) (ne : x ≠ y) :
    AtBoth 1 2 x y {a} :=
  ⟨endpoints _ (Lower.via i j.symm ne),endpoints _ (Lower.via j i.symm ne.symm)⟩

namespace Ports

variable (p : Ports a b d)
include p

theorem two (i : Step x a) (j : Step y b) (ne : x ≠ y)
    (hx : x ∉ lanes a b d) (hy : y ∉ lanes a b d) (l : 2 ≤ m) :
    AtBoth m 5 x y (lanes a b d) := by
  have e : lanes b a d = lanes a b d := Set.union_comm ..
  have g := p.long i j.symm ne hx hy _ l
  have f := p.flip.long j i.symm ne.symm (e.symm ▸ hy) (e.symm ▸ hx) _ l
  rw [e] at f
  rw [show m+1 = span [m] by simp [span,body]] at g f
  exact ⟨endpoints _ g,endpoints _ f⟩

theorem finish (i : Step x a) (hx : x ∉ lanes a b d) (l : 0 < m) :
    AtBoth m 4 x b (lanes a b d) := by
  have r : lanes b a d = lanes a b d := Set.union_comm ..
  have g := (Wire.edge i (step_ne i)).append (p.connect m l) (by
    rintro z (rfl|e) h
    · exact (hx h).elim
    exact e)
  have q := p.flip.connect m l
  rw [r] at q
  have f := q.append (Wire.edge i.symm (step_ne i.symm)) (by
    rintro z h (e|t)
    · exact e
    exact (hx (Set.mem_singleton_iff.mp t ▸ h)).elim)
  rw [show 1+m = span [m] by simp [span,body,add_comm]] at g
  rw [show m+1 = span [m] by simp [span,body]] at f
  have u : a ∈ lanes a b d := .inl ⟨0,ray_zero ..⟩
  refine ⟨endpoints _ (g.mono ?_ le_rfl),endpoints _ (f.mono ?_ le_rfl)⟩
  all_goals intro z; simp only [edgeZone,Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff]; grind

theorem up : Ports (a+d) (b+d) d := by
  refine ⟨p.direction,p.adjacent.shift d,?_,?_⟩
  · exact p.diagonal.elim (fun e => .inl (e.shift d)) (fun e => .inr (e.shift d))
  intro i j e
  apply p.separate (i+1) (j+1)
  rw [ray_step,ray_step]
  unfold ray at e ⊢
  rwa [add_right_comm a,add_right_comm b] at e

end Ports

theorem rays_up (a b d : Cell) :
    lanes (a+d) (b+d) d = upperRay a d ∪ upperRay b d := by
  have e (v : Cell) : ray (v+d) d = fun i => ray v d (i+1) := by
    funext i
    rw [ray_step]; unfold ray; exact add_right_comm ..
  rw [lanes,e,e]; rfl

theorem in_high {a b d : Cell} (p : Ports a b d) :
    a ∉ lanes (a+d) (b+d) d ∧ b ∉ lanes (a+d) (b+d) d := by
  rw [rays_up]
  constructor <;> rintro (⟨k,t⟩|⟨k,t⟩)
  · have := (rail a p.direction).inj (t.trans (ray_zero _ _).symm)
    omega
  · exact p.separate 0 (k+1) ((ray_zero ..).trans t.symm)
  · exact p.separate (k+1) 0 (t.trans (ray_zero ..).symm)
  have := (rail b p.direction).inj (t.trans (ray_zero _ _).symm)
  omega

theorem base_and_top {u v : Cell} (p : Ports a b d)
    (i : Step x u) (j : Step y v) (ne : x ≠ y) (h : Step u v)
    (left : Step u (a+d)) (mid : Step (a+d) v) (right : Step (b+d) v)
    (hu : u ∉ lanes (a+d) (b+d) d) (hv : v ∉ lanes (a+d) (b+d) d)
    (su : u ∈ s) (sv : v ∈ s) (up : upperRay a d ∪ upperRay b d ⊆ s)
    (hx : x ∉ s) (hy : y ∉ s) (l : 2 ≤ m) :
    AtBoth m 7 x y s := by
  have r := p.up.both left right h (.inl mid) hu hv
  have z := r.mono (t:=s) (by
    unfold zone; rw [rays_up]; exact Set.insert_subset su (Set.insert_subset sv up))
  rw [show m = m-2+2 by omega]
  exact AtBoth.shell (z.1 _) (z.2 _) i j ne hx hy

end HP3D.Lower
