module

public import FccHP.Seal

/-! Indexing both sides of a finite chart. The arguments work in either
orientation. The central row is shared, so a step through it may change side. -/
@[expose] public section
namespace FccHP.Fold
variable {w : Word} {f : Fold w} {x y d v p q z : Site}
  {n i j : ℕ} {h l : ℕ → Site}

abbrev hit (d v : Site) (h : ℕ → Site) (i j : ℕ) (x : Site) :=
  x = h i + j • v ∨ x = h i + j • v + d

def sheet (d v : Site) (n : ℕ) (h : ℕ → Site) (x : Site) :=
  ∃ i j, i ≤ n ∧ i+j ≤ 2*n ∧ hit d v h i j x

abbrev onPatch (d v : Site) (n : ℕ) (h l : ℕ → Site) (x : Site) :=
  sheet d v n h x ∨ sheet d v n l x

theorem Chart.swap (a : f.Chart x d v p q n h l) : f.Chart x d v q p n l h :=
  ⟨a.minus,a.plus,by rw [a.minus.zero,← a.plus.zero]; exact a.center⟩

theorem Patch.swap (a : f.Patch x d v p q n h l) : f.Patch x d v q p n l h := by
  have e := a.minus.zero.trans a.plus.zero.symm
  refine ⟨⟨a.minus,a.plus,?_⟩,?_⟩
  · rw [e]; exact a.center
  · rw [e]; exact a.middle

theorem Half.next (a : f.Half x y d v p n n h) (hi : i < n) (hj : 0 < j)
    (r : i+j < 2*n) (step : z = h i+j • v+p ∨ z = h i+j • v+p-v) :
    sheet d v n h z := by
  rcases step with e|e
  · refine ⟨i+1,j,hi,by omega,?_⟩
    rcases a.step i hi with u|u
    · exact .inl (by rw [e,u]; abel)
    · exact .inr (by rw [e,u]; abel)
  · refine ⟨i+1,j-1,hi,by omega,?_⟩
    rw [show j = (j-1)+1 by omega, succ_nsmul] at e
    rcases a.step i hi with u|u
    · exact .inl (by rw [e,u]; abel)
    · exact .inr (by rw [e,u]; abel)

theorem Half.previous (a : f.Half x y d v p n n h) (b : Frame d v p q)
    (hi : i+1 ≤ n) (r : i+1+j < 2*n)
    (step : z = h (i+1)+j • v+q ∨ z = h (i+1)+j • v+q-v) :
    sheet d v n h z := by
  have eq : q = d+v-p := by rw [← b.sum]; abel
  rcases step with e|e
  · refine ⟨i,j+1,by omega,by omega,?_⟩
    rcases a.step i hi with u|u
    · exact .inr (by rw [e,u,eq,succ_nsmul]; abel)
    · exact .inl (by rw [e,u,eq,succ_nsmul]; abel)
  · refine ⟨i,j,by omega,by omega,?_⟩
    rcases a.step i hi with u|u
    · exact .inr (by rw [e,u,eq]; abel)
    · exact .inl (by rw [e,u,eq]; abel)

theorem Sealed.neighbor (a : f.Sealed x d) (e : y = x ∨ y = x+d)
    (o : z ∈ f.opps y) : z = x ∨ z = x+d ∨ z ∈ common x (x+d) := by
  rcases e with rfl|rfl
  · exact .inr (Finset.mem_insert.mp (a.1 o))
  · rcases Finset.mem_insert.mp (a.2 o) with t|t
    · exact .inl t
    · rw [common_comm] at t
      exact .inr (.inr t)

theorem Chart.neighbor (a : f.Chart x d v p q n h l) (b : Frame d v p q)
    (hi : i < n) (hj : 0 < j) (r : i+j < 2*n)
    (s : hit d v h i j y) (c : f.Clean 3 y) (o : z ∈ f.opps y) :
    onPatch d v n h l z := by
  have centers : Touch y (h i+j • v) ∧ Touch y (h i+j • v+d) := by
    have step := adj_add b.normal (h i+j • v)
    rcases s with rfl|rfl
    · exact ⟨.inl rfl,.inr step⟩
    · exact ⟨.inr (adj_symm step),.inl rfl⟩
  have guard := (a.plus.rows i hi.le).interior b hj (by omega)
    (c.at_touch (s := 2) centers.1).clear (c.at_touch (s := 2) centers.2).clear
  rcases guard.neighbor s o with e|e|t
  · exact .inl ⟨i,j,hi.le,r.le,.inl e⟩
  · exact .inl ⟨i,j,hi.le,r.le,.inr e⟩
  have cases := (b.pairs (h i+j • v)).cases t
  rcases or_assoc.mpr cases with e|e
  · exact .inl (a.plus.next hi hj r e)
  · cases i with
    | zero =>
      rw [a.plus.zero,← a.minus.zero] at e
      exact .inr (a.minus.next hi hj r e)
    | succ i =>
      exact .inl (a.plus.previous b hi.le r e)

end FccHP.Fold
