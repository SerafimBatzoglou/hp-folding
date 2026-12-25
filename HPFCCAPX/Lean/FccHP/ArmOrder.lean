module

public import FccHP.Samples

/-! Minimum traversals on the same side of a marker cannot pass
each other. Consecutive samples change the doubled axial coordinate
by one and a tie on a common row would reuse a letter. -/
@[expose] public section
namespace FccHP.Fold.Post
variable {w : Word} {f : Fold w} {q k M R T : ℕ} {L : Alphabet q k M}
  {A B : f.Post L R T} {d v p a : Site} {W m : ℤ} {r : ℕ}

theorem sample_step (A : f.Post L R T) (h : f.Passage A.b (f.pos A.i) d v p W)
    (frame : Frame d v p a) (hr : r < A.b.half) :
    dot (A.sample (r+1)) v = dot (A.sample r) v+1 ∨
    dot (A.sample (r+1)) v = dot (A.sample r) v-1 := by
  obtain ⟨i,left⟩ := A.sample_site h hr.le
  obtain ⟨j,right⟩ := A.sample_site h (show r+1 ≤ A.b.half by omega)
  have near := A.sample_near h frame hr
  have pv : dot p v = 1 := by rw [dot_comm]; exact dot_adj frame.axis frame.up frame.up'
  simp only [left,right,dot_add,dot_zscale,pv,dot_self frame.axis] at near ⊢
  omega

theorem sample_distinct (space : 4*M+6 ≤ R/4) (ne : A.i ≠ B.i) (ha : r < A.b.half)
    (hb : r < B.b.half) : A.sample r ≠ B.sample r := by
  intro eq
  rw [sample,sample,ite_eq_left ha,ite_eq_left hb] at eq
  have same : A.b.atIdx (2*r+1) = B.b.atIdx (2*r+1) := f.unique eq
  have u : A.b.atIdx (2*r+1) ∈ A.b.letters :=
    A.b.mem.mpr ⟨_,by unfold Piece.len; omega,rfl⟩
  have t : A.b.atIdx (2*r+1) ∈ B.b.letters :=
    B.b.mem.mpr ⟨2*r+1,by unfold Piece.len; omega,same.symm⟩
  have eq' := A.b.unique u t
  have hb' := B.leg.attached
  rw [← eq'] at hb'
  exact ne (bonded_unique (A.center space) (B.center space) A.leg.attached hb' A.b.stop)

theorem sample_order (space : 4*M+6 ≤ R/4) (frame : Frame d v p a)
    (h : f.Passage A.b (f.pos A.i) d v p W) (g : f.Passage B.b (f.pos B.i) d v p W)
    (pos : 0 < m) (row : f.pos B.i = onRow (f.pos A.i) v m) (hr : r ≤ A.b.half) :
    dot (A.sample r) v+2 ≤ dot (B.sample r) v := by
  have ea := h.1
  have eb := g.1
  unfold Piece.len at ea eb
  have size : A.b.half = B.b.half := by omega
  have start : dot (f.pos A.i) v+2 ≤ dot (f.pos B.i) v := by
    rw [row,onRow.project frame.axis]; omega
  have ne : A.i ≠ B.i := by intro eq; rw [eq] at start; omega
  have walk (n : ℕ) (r : ℕ) (atR : r+n = A.b.half) :
      dot (A.sample r) v+2 ≤ dot (B.sample r) v := by
    induction n generalizing r with
    | zero =>
      rw [Nat.add_zero] at atR
      rw [atR,A.last_sample,size,B.last_sample]
      exact start
    | succ n ih =>
      have next := ih (r+1) (by omega)
      have ar : r < A.b.half := by omega
      have br : r < B.b.half := by omega
      have stepA := A.sample_step h frame ar
      have stepB := B.sample_step g frame br
      have le : dot (A.sample r) v ≤ dot (B.sample r) v := by omega
      obtain ⟨i,left⟩ := A.sample_site h ar.le
      obtain ⟨j,right⟩ := B.sample_site g br.le
      have eq : B.sample r = onRow (A.sample r) v (m+j-i) := by
        simp only [left,right,row,onRow,sub_zsmul,add_zsmul]; abel
      have nonzero : m+j-i ≠ 0 := by
        intro e
        rw [e,onRow,zero_zsmul,add_zero] at eq
        exact sample_distinct space ne ar br eq.symm
      rw [eq,onRow.project frame.axis] at le ⊢
      omega
  exact walk (A.b.half-r) r (by omega)

theorem tip_order (space : 4*M+6 ≤ R/4) (frame : Frame d v p a)
    (h : f.Passage A.b (f.pos A.i) d v p W) (g : f.Passage B.b (f.pos B.i) d v p W)
    (pos : 0 < m) (row : f.pos B.i = onRow (f.pos A.i) v m) :
    dot (f.pos A.b.start) v+2 ≤ dot (f.pos B.b.start) v := by
  have first := (A.sample_pair h A.b.pos).2
  have last := (B.sample_pair g B.b.pos).2
  rw [Nat.mul_zero,prefix_start] at first last
  rw [first,last,dot_add,dot_add,frame.dv,add_zero,add_zero]
  exact sample_order space frame h g pos row (Nat.zero_le _)

end FccHP.Fold.Post
