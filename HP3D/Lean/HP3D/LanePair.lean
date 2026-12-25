module

public import HP3D.Ports

/-! Checks shared by movable layers and the independently shifted sheet.
The containing zone includes the endpoints and both exterior rays. -/
@[expose] public section
namespace HP3D.Lower
open Grid FccHP

def Routes (x y : Cell) (s : Set Cell) :=
  ∀ m, Placed [m] s x y 5 {site x,site y}

def Both (x y : Cell) (s : Set Cell) := Routes x y s ∧ Routes y x s

variable {x y a b d : Cell} {s t : Set Cell}

theorem Both.mono (h : Both x y s) (e : s ⊆ t) : Both x y t :=
  ⟨fun m => (h.1 m).mono e le_rfl (Finset.Subset.refl _),
   fun m => (h.2 m).mono e le_rfl (Finset.Subset.refl _)⟩

theorem Ports.flip (p : Ports a b d) : Ports b a d :=
  ⟨p.direction,p.adjacent.symm,
    p.diagonal.elim (fun h => .inr h.symm) (fun h => .inl h.symm),
    fun i j => Ne.symm (p.separate j i)⟩

theorem Ports.both (p : Ports a b d) (i : Step x a) (j : Step b y)
    (h : Step x y) (common : Step a y ∨ Step x b)
    (hx : x ∉ lanes a b d) (hy : y ∉ lanes a b d) : Both x y (zone x y a b d) := by
  have e : lanes b a d = lanes a b d := Set.union_comm ..
  refine ⟨p.route i j h common hx hy,?_⟩
  have c : Step b x ∨ Step y a :=
    common.elim (fun h => .inr h.symm) (fun h => .inl h.symm)
  have r : Routes y x (zone y x b a d) :=
    p.flip.route j.symm i.symm h.symm c (e.symm ▸ hy) (e.symm ▸ hx)
  rwa [zone,e,Set.insert_comm] at r

theorem ray_apart (axis : Axis) (a0 : a axis ≠ b axis) (d0 : d axis = 0) :
    ∀ i j, ray a d i ≠ ray b d j := by
  intro i j e
  apply a0
  simpa [ray,d0] using congrFun e axis

def pt (x y z : ℤ) : Cell := ![x,y,z]

@[simp] theorem px (x y z : ℤ) : pt x y z 0 = x := rfl
@[simp] theorem py (x y z : ℤ) : pt x y z 1 = y := rfl
@[simp] theorem pz (x y z : ℤ) : pt x y z 2 = z := rfl

theorem step_delta (a b : Cell) :
    Step a b ↔ site (pt (b 0-a 0) (b 1-a 1) (b 2-a 2)) ∈ dirs := by
  have e : pt (b 0-a 0) (b 1-a 1) (b 2-a 2) = b-a := by
    funext i
    fin_cases i <;> rfl
  rw [e,site_sub]
  rfl

theorem parallel (h : Step x y) (dir : Step 0 d) (diag : Step (x+d) y ∨ Step x (y+d))
    (axis : Axis) (diff : x axis ≠ y axis) (zero : d axis = 0) :
    Both x y (zone x y (x+d) (y+d) d) := by
  have r : Ports (x+d) (y+d) d := by
    refine ⟨dir,h.shift d,?_,ray_apart axis (by simpa using diff) zero⟩
    exact diag.elim (fun a => .inl (a.shift d)) (fun a => .inr (a.shift d))
  have sep := ray_apart axis diff zero
  have f (p : Cell) (i : ℕ) : ray (p+d) d i = ray p d (i+1) := by
    rw [ray_step]
    simp [ray,add_right_comm]
  have nx : x ∉ lanes (x+d) (y+d) d := by
    rintro (⟨i,e⟩|⟨i,e⟩)
    · rw [f] at e
      have := (rail x dir).inj (e.trans (ray_zero x d).symm)
      omega
    · apply sep 0 (i+1)
      rw [ray_zero,← f,e]
  have ny : y ∉ lanes (x+d) (y+d) d := by
    rintro (⟨i,e⟩|⟨i,e⟩)
    · apply sep (i+1) 0
      rw [ray_zero,← f,e]
    rw [f] at e
    have := (rail y dir).inj (e.trans (ray_zero y d).symm)
    omega
  apply r.both _ _ h diag nx ny
  · simpa [add_comm] using dir.shift x
  simpa [add_comm] using (dir.shift y).symm

end HP3D.Lower
