module

public import HP3D.Placed

/-! A disjoint exterior lane pair routes any prescribed number of
interior beads. Interior H's can also be left uncredited. -/
@[expose] public section
namespace HP3D.Lower
open FccHP Grid

def ray (a d : Cell) : Track := fun i => a + i • d

@[simp] theorem ray_zero (a d : Cell) : ray a d 0 = a := by simp [ray]

theorem ray_step (a d : Cell) (n : ℕ) : ray a d (n+1) = ray a d n + d := by
  simp only [ray,add_smul,one_smul,add_assoc]

theorem rail (a : Cell) {d : Cell} (hd : Step 0 d) : Rail (ray a d) := by
  have ne : d ≠ 0 := by
    intro h
    rw [h] at hd
    exact adj_irrefl _ hd
  obtain ⟨j,hj⟩ := Function.ne_iff.mp ne
  change d j ≠ 0 at hj
  refine ⟨?_,?_,d,ray_step a d⟩
  · intro i k e
    have eq := congrFun (add_left_cancel (show a + i • d = a + k • d from e)) j
    simp only [Pi.smul_apply,nsmul_eq_mul] at eq
    exact_mod_cast mul_right_cancel₀ hj eq
  intro i
  rw [ray_step]
  simpa [add_comm] using hd.shift (ray a d i)

def lanes (a b d : Cell) := Set.range (ray a d) ∪ Set.range (ray b d)

structure Ports (a b d : Cell) : Prop where
  direction : Step 0 d
  adjacent : Step a b
  diagonal : Step (a+d) b ∨ Step a (b+d)
  separate : ∀ i j, ray a d i ≠ ray b d j

variable {x y a b d : Cell} {s : Set Cell} {n k : ℕ}

theorem Ports.connect (p : Ports a b d) (n : ℕ) (hn : 0 < n) : Wire (lanes a b d) a b n 3 := by
  have rung (i : ℕ) : Step (ray a d i) (ray b d i) := p.adjacent.shift _
  have diag (i : ℕ) :
      Step (ray a d (i+1)) (ray b d i) ∨ Step (ray a d i) (ray b d (i+1)) := by
    rw [ray_step,ray_step]
    unfold ray
    rcases p.diagonal with h|h
    · left
      rw [add_right_comm]
      exact h.shift _
    right
    rw [add_right_comm b]
    exact h.shift _
  simpa only [ray_zero,lanes] using ladder (rail a p.direction) (rail b p.direction)
    p.separate rung diag n hn

theorem step_ne (h : Step x y) : x ≠ y := by
  rintro rfl
  exact adj_irrefl _ h

theorem enter_exit (h : Wire s a b n k) (i : Step x a) (j : Step b y)
    (ne : x ≠ y) (hx : x ∉ s) (hy : y ∉ s) :
    Wire (insert x (insert y s)) x y (n+2) (k+2) := by
  have r := (Wire.edge i (step_ne i)).append h (by
    intro z l v
    exact (Set.mem_insert_iff.mp l).resolve_left (fun e => hx (e ▸ v)))
  have q := r.append (Wire.edge j (step_ne j)) (by
    intro z l v
    apply (Set.mem_insert_iff.mp v).resolve_right
    rintro (e : z = y)
    subst z
    rcases l with l|l
    · exact (Set.mem_insert_iff.mp l).elim (Ne.symm ne) (fun e => hy (by
        rw [Set.mem_singleton_iff.mp e]
        obtain ⟨v,t,_⟩ := h
        rw [← t.start]; exact t.inside _ (Nat.zero_le _)))
    exact hy l)
  rw [show n+2 = 1+n+1 by omega]
  refine q.mono ?_ (by omega)
  have a_in : a ∈ s := by
    obtain ⟨v,t,_⟩ := h
    rw [← t.start]; exact t.inside _ (Nat.zero_le _)
  have b_in : b ∈ s := by
    obtain ⟨v,t,_⟩ := h
    rw [← t.finish]; exact t.inside _ le_rfl
  intro z hz
  simp only [Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff] at hz ⊢
  grind

theorem Ports.long (p : Ports a b d) (i : Step x a) (j : Step b y) (ne : x ≠ y)
    (hx : x ∉ lanes a b d) (hy : y ∉ lanes a b d) (m : ℕ) (hm : 2 ≤ m) :
    Wire (insert x (insert y (lanes a b d))) x y (m+1) 5 := by
  have t := enter_exit (p.connect (m-1) (by omega)) i j ne hx hy
  rw [show m-1+2 = m+1 by omega] at t
  exact t

theorem via (i : Step x a) (j : Step a y) (ne : x ≠ y) :
    Wire (insert x (insert y {a})) x y 2 2 := by
  have w : Wire {a} a a 0 0 := by
    refine ⟨_,Trace.zero (Set.mem_singleton a),?_,steps_any _ _⟩
    intro u hu v hv _
    omega
  exact enter_exit w i j ne (step_ne i) (step_ne j).symm

def zone (x y a b d : Cell) := insert x (insert y (lanes a b d))

theorem Ports.route (p : Ports a b d) (i : Step x a) (j : Step b y)
    (h : Step x y) (common : Step a y ∨ Step x b)
    (hx : x ∉ lanes a b d) (hy : y ∉ lanes a b d) (m : ℕ) :
    Placed [m] (zone x y a b d) x y 5 {site x,site y} := by
  apply endpoints
  rw [show span [m] = m+1 by simp [span,body]]
  match m with
  | 0 =>
    refine (Wire.edge h (step_ne h)).mono ?_ (by decide)
    exact Set.insert_subset_insert (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
  | 1 =>
    have f {u : Cell} (z : u ∈ lanes a b d) : insert x (insert y {u}) ⊆ zone x y a b d :=
      Set.insert_subset_insert (Set.insert_subset_insert (Set.singleton_subset_iff.mpr z))
    rcases common with e|e
    · exact (via i e (step_ne h)).mono (f (.inl ⟨0,ray_zero a d⟩)) (by decide)
    exact (via e j (step_ne h)).mono (f (.inr ⟨0,ray_zero b d⟩)) (by decide)
  | m+2 => exact p.long i j (step_ne h) hx hy _ (by omega)

end HP3D.Lower
