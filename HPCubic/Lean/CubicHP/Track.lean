module

public import CubicHP.Cartesian

/-! Finite walks indexed by the number of steps. An endpoint shared by
two pieces has one index in their concatenation. -/
@[expose] public section
namespace CubicHP.Ratio.Grid

abbrev Track := ℕ → Cell

def steps (v : Track) (n : ℕ) : Path :=
  (List.range n).map fun i => site (v (i+1)) - site (v i)

@[simp] theorem steps_length (v : Track) (n : ℕ) : (steps v n).length = n := by
  simp [steps]

theorem steps_get (v : Track) (n i : ℕ) (h : i < (steps v n).length) :
    (steps v n)[i] = site (v (i+1)) - site (v i) := by
  simp [steps]

theorem steps_eq {v w : Track} {n : ℕ} (h : ∀ i ≤ n, v i = w i) :
    steps v n = steps w n := by
  apply List.ext_getElem
  · simp
  intro i a b
  simp only [steps_length] at a b
  rw [steps_get,steps_get,h i a.le,h _ a]

theorem steps_add (v : Track) (n m : ℕ) :
    steps v (n+m) = steps v n ++ steps (fun j => v (n+j)) m := by
  apply List.ext_getElem
  · simp
  intro i a b
  rw [steps_get]
  by_cases e : i < n
  · rw [List.getElem_append_left (by simpa using e),steps_get]
  rw [List.getElem_append_right (by simpa using le_of_not_gt e),steps_get]
  simp [← Nat.add_assoc, Nat.add_sub_of_le (le_of_not_gt e)]

theorem steps_any (v : Track) (n : ℕ) : Short n (steps v n) := by
  induction n with
  | zero => exact ⟨[],le_rfl,rfl⟩
  | succ n ih =>
    rw [steps_add]
    exact ih.append ⟨[(1,site (v (n+1)) - site (v (n+0)))],le_rfl,rfl⟩

theorem steps_line (v : Track) (n : ℕ) (d : Cell)
    (h : ∀ i < n, v (i+1) = v i + d) : Short 1 (steps v n) := by
  refine ⟨[(n,site d)],le_rfl,?_⟩
  simp only [expand,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  apply List.ext_getElem
  · simp
  intro i a b
  rw [List.getElem_replicate,steps_get,h i (by simpa using b),site_add,add_sub_cancel_left]

structure Trace (s : Set Cell) (x y : Cell) (n : ℕ) (v : Track) : Prop where
  start : v 0 = x
  finish : v n = y
  inside : ∀ i ≤ n, v i ∈ s
  step : ∀ i < n, Step (v i) (v (i+1))

def Simple (v : Track) (n : ℕ) := ∀ i ≤ n, ∀ j ≤ n, v i = v j → i = j

def paste (v : Track) (n : ℕ) (w : Track) : Track :=
  fun i => if i ≤ n then v i else w (i-n)

variable {x y z : Cell} {s t : Set Cell} {n m : ℕ} {v w : Track}

theorem aligned_track (v : Track) (h : ∀ i < n, Step (v i) (v (i+1)))
    (k : ℕ) (le : k ≤ n) : Aligned (v 0) (v k) k := by
  induction k with
  | zero => simp [Aligned]
  | succ i ih =>
    have a := ih (by omega)
    have b := (h i le).aligned
    unfold Aligned at *
    omega

theorem paste_left (v : Track) (n : ℕ) (w : Track) {i : ℕ} (hi : i ≤ n) :
    paste v n w i = v i := ite_eq_left hi

theorem paste_right (h : v n = w 0) (i : ℕ) : paste v n w (n+i) = w i := by
  cases i with
  | zero => exact (paste_left v n w le_rfl).trans h
  | succ i => simp [paste]

theorem steps_paste (h : v n = w 0) (m : ℕ) :
    steps (paste v n w) (n+m) = steps v n ++ steps w m := by
  rw [steps_add,steps_eq (w := v) (fun _ hi => paste_left v n w hi),
    steps_eq (w := w) (fun i _ => paste_right h i)]

theorem Trace.mono (a : Trace s x y n v) (sub : s ⊆ t) : Trace t x y n v :=
  ⟨a.start,a.finish,fun i hi => sub (a.inside i hi),a.step⟩

theorem Trace.append (a : Trace s x y n v) (b : Trace t y z m w) :
    Trace (s ∪ t) x z (n+m) (paste v n w) := by
  have e := a.finish.trans b.start.symm
  refine ⟨(paste_left _ _ _ (Nat.zero_le _)).trans a.start,
    (paste_right e m).trans b.finish, ?_, ?_⟩
  · intro i hi
    by_cases h : i ≤ n
    · rw [paste_left _ _ _ h]; exact .inl (a.inside i h)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : n ≤ i)
    rw [paste_right e]
    exact .inr (b.inside j (by omega))
  intro i hi
  by_cases h : i < n
  · rw [paste_left _ _ _ h.le,paste_left _ _ _ h]; exact a.step _ h
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : n ≤ i)
  rw [Nat.add_assoc,paste_right e,paste_right e]
  exact b.step j (by omega)

theorem Trace.reverse (a : Trace s x y n v) :
    Trace s y x n (fun i => v (n-i)) := by
  refine ⟨a.finish,by simpa using a.start,fun _ _ => a.inside _ (Nat.sub_le _ _),?_⟩
  intro i hi
  have e := (a.step (n-(i+1)) (by omega)).symm
  rw [show n-(i+1)+1 = n-i by omega] at e
  exact e

theorem Simple.append (a : Trace s x y n v) (b : Trace t y z m w) (p : Simple v n)
    (q : Simple w m) (unique : ∀ d ∈ s, d ∈ t → d = y) :
    Simple (paste v n w) (n+m) := by
  have e := a.finish.trans b.start.symm
  have mix {i j : ℕ} (hi : i ≤ n) (hj : j ≤ m) (h : v i = w j) : i = n+j := by
    have m := unique _ (a.inside i hi) (h.symm ▸ b.inside j hj)
    have i' := p i hi n le_rfl (m.trans a.finish.symm)
    have j' := q j hj 0 (Nat.zero_le _) (h.symm.trans (m.trans b.start.symm))
    omega
  intro i hi j hj h
  by_cases l : i ≤ n
  · rw [paste_left _ _ _ l] at h
    by_cases r : j ≤ n
    · rw [paste_left _ _ _ r] at h; exact p i l j r h
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : n ≤ j)
    rw [paste_right e] at h
    exact mix l (by omega) h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : n ≤ i)
  rw [paste_right e] at h
  by_cases r : j ≤ n
  · rw [paste_left _ _ _ r] at h
    exact (mix r (by omega) h.symm).symm
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (by omega : n ≤ j)
  rw [paste_right e] at h
  exact congrArg (n+·) (q k (by omega) u (by omega) h)

end CubicHP.Ratio.Grid
