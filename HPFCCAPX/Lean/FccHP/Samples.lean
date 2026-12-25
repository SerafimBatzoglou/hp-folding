module

public import FccHP.WindowsSync

/-! Sample an arm on the black site of each normal pair, with the
HHH center as a last sample. A single common frame can be used for
every arm on the same face of an axial row. -/
@[expose] public section
namespace FccHP.Fold.Post
open Rising Panel
variable {w : Word} {f : Fold w} {q k M R T : ℕ} {L : Alphabet q k M}
  {x d v p a : Site} {l u : ℤ → ℤ} {y z t j W : ℤ} {r : ℕ}
  (A : f.Post L R T)

theorem passage (space : 4*M+6 ≤ R/4)
    (g : f.Bounded x d v p a (R/4) k M l u) (s : Sight (R/4) l u y z t j)
    (same : A.dock.d = d) (site : f.pos A.i = middle x d v p l z j) :
    f.Passage A.b (f.pos A.i) d v p (t-z) := by
  have correct := (A.clock _ _ _ _ _ _ _ _ _ _ _ _ g s site).1
  obtain ⟨b,e,h⟩ := (g.sight_arms s).mp (correct _ A.leg.attached)
  have eq := A.b.unique A.b.finish_mem (by rw [← e]; exact b.finish_mem)
  subst b
  rw [← site] at h
  rcases h with low|high
  · have old := low.1
    have read := (A.read space g s same site).1
    unfold Piece.len at old
    rw [A.leg.width] at old
    exact (L.unequal A.tag (by omega)).elim
  · exact high

def sample (r : ℕ) := if r < A.b.half then f.prefixPath A.b.start (2*r+1) else f.pos A.i

theorem last_sample : A.sample A.b.half = f.pos A.i := by simp [sample]

theorem sample_pair (h : f.Passage A.b (f.pos A.i) d v p W) (hr : r < A.b.half) :
    (∃ j : ℤ, A.sample r = f.pos A.i+(W-r) • p+j • v) ∧
    f.prefixPath A.b.start (2*r) = A.sample r+d := by
  obtain ⟨j,white,black⟩ := h.2 r (by unfold Piece.len; omega)
  rw [sample,ite_eq_left hr,black]
  exact ⟨⟨j,rfl⟩,white⟩

theorem sample_site (h : f.Passage A.b (f.pos A.i) d v p W) (hr : r ≤ A.b.half) :
    ∃ j : ℤ, A.sample r = f.pos A.i+(W-r) • p+j • v := by
  rcases hr.eq_or_lt with rfl|lt
  · have := h.1
    unfold Piece.len at this
    exact ⟨0,by rw [last_sample,show W-A.b.half = 0 by omega,zero_zsmul,zero_zsmul,add_zero,add_zero]⟩
  · exact (A.sample_pair h lt).1

theorem sample_near (h : f.Passage A.b (f.pos A.i) d v p W) (frame : Frame d v p a)
    (hr : r < A.b.half) :
    -2 ≤ dot (A.sample (r+1)) v - dot (A.sample r) v ∧
    dot (A.sample (r+1)) v - dot (A.sample r) v ≤ 2 := by
  have e : A.sample r = f.prefixPath A.b.start (2*r+1) := ite_eq_left hr
  by_cases lt : r+1 < A.b.half
  · have edge := f.adj_of_along (mem_alt.mp (A.b.run.chain (2*r+1) (by omega))).1
    change Adj (f.prefixPath A.b.start (2*r+1)) (f.prefixPath A.b.start (2*r+1+1)) at edge
    rw [← e,show 2*r+1+1 = 2*(r+1) by omega,(A.sample_pair h lt).2] at edge
    have g := dot_box (adj_box edge) frame.axis
    rw [dot_add,frame.dv] at g
    omega
  · have edge := f.adj_of_along (Finset.mem_filter.mp A.leg.attached).2
    have endEq : A.sample r = f.pos A.b.finish := by
      rw [e,show 2*r+1 = A.b.len-1 by unfold Piece.len; omega]
      rfl
    rw [endEq,sample,ite_eq_right lt]
    have := dot_box (adj_box (adj_symm edge)) frame.axis
    omega

end FccHP.Fold.Post
