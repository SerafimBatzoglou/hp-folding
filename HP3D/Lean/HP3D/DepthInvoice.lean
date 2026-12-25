module

public import HP3D.DepthBottom

/-! The residual from all priced runs in a row is exactly the common linear functional applied to its physical counts by height. -/
@[expose] public section
namespace HP3D.Profile.Runs.Depth
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


open Posts
variable {t : Key}

theorem block_invoice (b : Block t.k) :
    invoice t b.posts.length (densityCount b.posts)=owed t b := by
  have d := b.ok.depth
  have a := b.below (j:=0) (by omega)
  have c := b.below (j:=1) (by omega)
  have e (j : ℕ) : layer b.posts j ≤ b.n := b.size ▸ List.countP_le_length
  have u : (∑ i ∈ range (t.k-1), ((b.n:ℝ)-densityCount b.posts i)) = (b.e:ℝ) := by
    have r (i : ℕ) : (b.n:ℝ)-densityCount b.posts i = ((b.n-layer b.posts i:ℕ):ℝ) :=
      (Nat.cast_sub (e i)).symm
    simp_rw [r]
    rw [← Nat.cast_sum,b.total]
  have gap (j z : ℕ) (g : layer b.posts j+z=b.n) :
      (b.n:ℝ)-densityCount b.posts j=(z:ℝ) := by
    rw [sub_eq_iff_eq_add',densityCount]
    exact_mod_cast g.symm
  rw [invoice,b.size,u,gap _ _ b.cuts,gap 0 (min b.e 2) (by omega),
    gap 1 (min 2 (b.e-2)) (by omega),densityCount,b.high,Nat.cast_add]
  unfold owed
  push_cast
  rfl

theorem list_invoice (l : List (Block t.k)) :
    invoice t (l.flatMap Block.posts).length (densityCount (l.flatMap Block.posts)) =
    (l.map (owed t)).sum := by
  induction l with
  | nil =>
    have z : densityCount []=fun _ => 0 := by funext i; simp [densityCount,layer]
    simpa [z] using invoice_zero t
  | cons b l ih =>
    rw [List.flatMap_cons,List.length_append,Nat.cast_add,Posts.add,invoice_add,block_invoice,
      ih,List.map_cons,List.sum_cons]

theorem row_invoice (s : Row t.k) :
    invoice t s.len (densityCount s.posts)=(s.blocks.map (owed t)).sum := by
  rw [← s.size]
  exact list_invoice _

theorem scaled {p : ℕ → ℝ} (d : 3 ≤ t.k) (h : ∀ i, p i ≤ 1) (g : p 0 ≤ p 1)
    (n : ℝ) (a : 0 ≤ n) :
    invoice t n (fun i => n*p i) ≤ n*totalEdges t.k p := by
  have e := invoice_mul t n 1 p
  rw [mul_one] at e
  rw [e]
  exact mul_le_mul_of_nonneg_left (suffices_edges d h g) a

end HP3D.Profile.Runs.Depth
