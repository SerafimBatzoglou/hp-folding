module

public import HP3D.DepthBridge

/-! The finite two-face estimate. The ideal transverse charge and the recovered quadratic now differ only through the usable width and error terms. -/
@[expose] public section
namespace HP3D.Profile.Runs.Depth
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


noncomputable section
variable {t : Sample} {j B M P W w s : ℕ} {χ V δ : ℝ} {p : ℕ → ℝ}
  {a b : Gaps} {f : Bool}

theorem Input.raw (d : Input t j χ V p δ B M P W w s) :
    2*(t.n*(M:ℝ)*V) ≤ HP3D.value t.n t.block +
      2*t.n*M*χ*totalEdges (key j).k p -
      2*((t.n-1:ℕ):ℝ)*(strip W w).card*(totalEdges (key j).k p-(6*(key j).k+7)*δ) +
      t.n*fee (key j).k M P t.span δ := by
  obtain ⟨a,b,k,r,e,l,q⟩ := Sweep.pieces d.large
  obtain ⟨F,h⟩ := d.setup q
  obtain ⟨G,g⟩ := d.setup l
  let _ : NeZero s := ⟨d.shifts.ne'⟩
  obtain ⟨u,v⟩ := joint h.ready g.ready d.prob d.pos.le
  have z := Nat.cast_le (α:=ℝ) |>.mpr (d.bridge h g e u)
  push_cast at z
  linarith only [v,z,h.subtotal (project u false),g.subtotal (project u true)]

theorem total_bounds {k : ℕ} (d : k ≤ 20) (h : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    0 ≤ totalEdges k p ∧ totalEdges k p ≤ 64 := by
  have x (i) : p i ^ 2 ≤ 1 := by nlinarith [(h i).1,(h i).2]
  have y (i) : p i * p (i+1) ≤ 1 := by
    simpa using mul_le_mul (h i).2 (h (i+1)).2 (h (i+1)).1 (by norm_num)
  unfold totalEdges transverse
  constructor
  · have a : 0 ≤ ∑ i ∈ range k, p i * p (i+1) :=
      sum_nonneg fun i _ => mul_nonneg (h i).1 (h (i+1)).1
    positivity
  have a := sum_le_sum (s:=range (k+1)) fun i _ => x i
  have b := sum_le_sum (s:=range k) fun i _ => y i
  simp at a b
  have z : (k:ℝ) ≤ 20 := by exact_mod_cast d
  linarith only [a,b,z,x 0]

end

end HP3D.Profile.Runs.Depth
