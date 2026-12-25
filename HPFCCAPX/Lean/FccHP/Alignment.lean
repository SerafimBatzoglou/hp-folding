module

public import FccHP.Cross

/-! Quantitative alignment of all nearby mixed components at a bend
of an unrestricted fold. All radii here are Cartesian. -/
@[expose] public section
namespace FccHP

variable {d e v u p q s t x y z : Site} {R T : ℕ}

theorem Frame.parallel (a : Frame d v p q) (b : Frame e v s t) :
    e = d ∨ e = -d := by
  have test : ∀ i ∈ dirs, ∀ j ∈ dirs, ¬ Touch i j → ¬ Touch i (-j) →
      ∀ k ∈ dirs, ¬ Touch k j → ¬ Touch k (-j) → k = i ∨ k = -i := by
    decide +kernel
  exact test _ a.normal _ a.axis a.orth a.orth' _ b.normal b.orth b.orth'

namespace Fold
variable {w : Word} {f : Fold w} {B : Finset Site}

theorem lattice_black (h : x ∈ f.black) : OnFCC x := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
  exact f.lattice i

theorem Uniform.reroot (h : f.Uniform B x d) (r : f.Reach B x y) : f.Uniform B y d :=
  ⟨h.clean,fun _ a => h.pair _ (r.trans a)⟩

theorem Uniform.shift (h : f.Uniform B z d) (a : Frame d v p q)
    (r : f.Reach B z x) (bx : x ∈ f.black) {i : ℤ} (k : Small R i)
    (m : box (R+2) x ⊆ B) : f.Reach B z (x+i • v) := by
  unfold Small at k
  by_cases e : 0 ≤ i
  · have j : i • v = i.toNat • v := by rw [← natCast_zsmul,Int.toNat_of_nonneg e]
    rw [j]
    exact (h.run a r bx (fun _ l => m (box_mono l (by omega)))).2
  · have j : i • v = (-i).toNat • (-v) := by
      rw [← natCast_zsmul,Int.toNat_of_nonneg (by omega),neg_zsmul,zsmul_neg,neg_neg]
    rw [j]
    exact (h.run a.reverse r bx (fun _ l => m (box_mono l (by omega)))).2

/-- A crossing calculated in the lattice basis is a common vertex
reachable by mixed steps within the observation box. -/
theorem Join.connect {K : ℕ} (c : f.Join K T d x y v u)
    (a : Frame d v p q) (b : Frame e u s t)
    (hx : f.Uniform B x d) (hy : f.Uniform B y e)
    (bx : x ∈ f.black) (by' : y ∈ f.black)
    (mx : box (T+K+2) x ⊆ B) (my : box (T+K+2) y ⊆ B) : f.Reach B y x := by
  obtain ⟨l,h,n,m,i,j,hi,hj,eq⟩ := c
  obtain ⟨black,rx⟩ := hx.follow (n := n) h (.start (mx (box_refl _ _))) bx
    (fun _ z => mx (box_mono z (by omega)))
  have left := hx.shift a rx black hi (fun _ z =>
    mx (box_mono (box_add (f.trace_box h x n) z) (by omega)))
  have right := hy.shift b (.start (my (box_refl _ _))) by' hj my
  rw [eq] at left
  exact right.trans left.symm

theorem BendAt.parallel (a : f.BendAt d x) (h : f.Rich (6*R) T d x)
    (le : 6*R ≤ T) (c : f.Clean (25*(4*T+4)+5) x)
    (by' : y ∈ f.black) (near : y ∈ box R x)
    (k : e ∈ dirs) (hy : f.Uniform (box (4*T+4) x) y e) : e = d ∨ e = -d := by
  have n := (f.mem_opps.mp a.2.1).1
  have nd : d ∈ dirs := by rwa [Adj,add_sub_cancel_left] at n
  obtain ⟨v,p,q,g⟩ := Frame.exists_frame nd
  obtain ⟨u,s,t,b⟩ := Frame.exists_frame k
  rcases h.cross g b.axis (lattice_black a.1) (lattice_black by') near le with eq|eq|j
  · subst u
    exact g.parallel b
  · have rev := b.reverse
    rw [eq,neg_neg] at rev
    exact g.parallel rev
  · have hx : f.Uniform (box (4*T+4) x) x d :=
      a.uniform (n := 4*T+3) c
    have path := j.connect g b hx hy a.1 by'
      (fun _ z => box_mono z (by omega))
      (fun _ z => box_mono (box_add near z) (by omega))
    exact .inl (a.fixed hy path (box_mono (adj_box n) (by omega)))

def Aligned (f : Fold w) (R T : ℕ) (d x : Site) :=
  ∀ y ∈ box R x, ∀ z ∈ f.opps y, ∃ e, (e = d ∨ e = -d) ∧ f.Uniform (box (4*T+4) x) y e

theorem BendAt.aligned (a : f.BendAt d x) (h : f.Rich (6*(R+1)) T d x)
    (le : 6*(R+1) ≤ T) (c : f.Clean (25*(4*T+4)+5) x) : f.Aligned R T d x := by
  intro y near z o
  obtain ⟨e,k,j⟩ := interface c o
  have hy : f.Uniform (box (4*T+4) x) y e := ⟨fun _ i => c.shift i,j⟩
  refine ⟨e,?_,hy⟩
  by_cases l : y ∈ f.black
  · exact a.parallel h le c l (box_mono near (by omega)) k hy
  have m : z ∈ f.black := by
    by_contra n
    exact (f.mem_opps.mp o).2 (iff_of_false l n)
  have z' := box_add near (adj_box (f.mem_opps.mp o).1)
  have path : f.Reach (box (4*T+4) x) y z :=
    (Reach.start (box_mono near (by omega))).step (box_mono z' (by omega)) o
  exact a.parallel h le c m z' k (hy.reroot path)

noncomputable def frontExceptions (f : Fold w) (R T : ℕ) :=
  f.badZone (25*(4*T+4)+5) ∪ f.sparse (6*(R+1)) T

theorem frontExceptions_bound (f : Fold w) (R T : ℕ) :
    (f.frontExceptions R T).card * (T+1) ≤
      f.bad.card * (2*(25*(4*T+4)+5)+1)^3 * (T+1) +
      288 * ((hs w).card * (2*(6*(R+1))+1)) := by
  unfold frontExceptions
  apply (Nat.mul_le_mul_right _ (Finset.card_union_le _ _)).trans
  rw [Nat.add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (thick_bound _ f.bad)) (f.sparse_bound _ _)

/-- The same exceptional set works for every possible bend orientation.
Includes mixed edges that enter the inner box only at their white end. -/
theorem alignment (le : 6*(R+1) ≤ T) (a : f.BendAt d x)
    (out : x ∉ f.frontExceptions R T) : f.Aligned R T d x := by
  have c := away_clean (fun i => out (Finset.mem_union_left _ i))
  exact a.aligned (a.rich (c.shrink (by omega))
    (fun i => out (Finset.mem_union_right _ i))) le c

end Fold
end FccHP
