module

public import HP3D.LiftRule

/-! Move the owner of a horizontal spare to a transverse route.
This cannot change any pairing decision, even if the owner is
the partner of a repair. -/
@[expose] public section
namespace HP3D.Lower.Patch
open Grid FccHP Finset
open scoped Classical
noncomputable section

open Mode Tier

namespace Line
variable {w : Line} {i j : ℕ} {t : Tier}

theorem spare_info (e : w.spare i) :
    ∃ hi : i < w.a.length, 2 ≤ w.a[i] ∧ w.miss i = false := by
  obtain ⟨_,l,g⟩ := e
  rw [requests_get] at g
  rw [requests_len] at l
  refine ⟨l,?_⟩
  change 2 ≤ w.a[i] ∧ asking w.a.length w.m i = false
  split at g
  · omega
  next h => exact ⟨g,by simpa using h⟩

structure Switch (w : Line) where
  move : ℕ → Prop
  allowed : ∀ i, move i → w.spare i
  next : ∀ i, move i → w.mode (i+1) = stay

namespace Switch
variable (u : Switch w)
def reroute : Line where
  a := w.a
  m := w.m
  loan := w.loan
  mode i := if u.move i then cross else w.mode i
  ready := w.ready
  alloc := w.alloc
  long i l g := by
    split at g
    next h => exact (spare_info (u.allowed i h)).choose_spec.1
    exact w.long i l g

theorem move_eq (i : ℕ) : u.reroute.mode i = if u.move i then cross else w.mode i := rfl

theorem denied_eq (i : ℕ) : u.reroute.deniedAt i = w.deniedAt i := by
  change (w.miss i && decide (u.reroute.mode i = stay)) = _
  rw [u.move_eq,deniedAt]
  split
  next h => rw [(spare_info (u.allowed _ h)).choose_spec.2]; rfl
  rfl

theorem used_eq (i : ℕ) : u.reroute.used i = w.used i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [used,u.denied_eq,ih,used]

theorem same_local (i : ℕ) (t : Tier) : u.reroute.localUse i t ↔ w.localUse i t := by
  unfold localUse
  rw [u.used_eq,u.move_eq]
  split
  next h => simp [show w.mode i = stay from (u.allowed i h).1]; rfl
  rfl

theorem keeps (i : ℕ) : u.reroute.spare i ↔ w.spare i ∧ ¬u.move i := by
  unfold spare
  rw [u.move_eq]; split
  next h => simp [h]
  next h => simp [h]; intro; rfl

theorem free_remains (e : w.free j t) : u.reroute.free j t :=
  ⟨fun b => e.1 ((u.same_local ..).mp b),fun i s => e.2 i ((u.keeps i).mp s).1⟩

theorem released (h : u.move i) (l : j < w.n) (p : w.loan i = j) :
    u.reroute.free j t := by
  have s := u.allowed i h
  obtain ⟨d,b⟩ := s.2
  refine ⟨?_,?_⟩
  · intro v
    obtain ⟨k,g⟩ := main_pos l ((u.same_local ..).mp v)
    have := w.alloc.available _ d b _ k p
    omega
  intro m f g
  obtain ⟨⟨_,q,y⟩,z⟩ := (u.keeps _).mp f
  have e := w.alloc.unique i d b m q y (p.trans g.symm)
  exact z (e ▸ h)

theorem clear (g : w.sideClear) : u.reroute.sideClear := by
  intro i l v
  rw [u.move_eq] at v
  split at v
  · simp at v
  rw [u.move_eq]
  split
  next h => rw [u.next _ h] at v; simp at v
  exact g i l v

theorem outgoing {x : ℤ} (e : u.reroute.abroad i x t) :
    w.abroad i x t ∨ (u.move i ∧ x = 0) := by
  rw [abroad,u.move_eq] at e
  split at e
  next h => right; exact ⟨h,by simpa using e⟩
  exact .inl e

end Switch
end Line
end
end HP3D.Lower.Patch
