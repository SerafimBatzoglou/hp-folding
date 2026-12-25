module
public import TriAPX.SideTable

/-! Identify the supports and the projected directions in actual
traversal order. The six upper supports sum to the three widths. -/
@[expose] public section
namespace TriAPX.Stops
open Finset Projection
variable {C : Circuit} {E R d : ℤ} (W : Stops C R d)

def common (i : Ray) := sharedAxis (W.dir i) (W.dir (i+1))
def faceDir (i : Ray) := faceIndex (W.dir i) (W.dir (i+1))
def alongDir (i : Ray) := heading (W.dir i) (W.dir (i+1))
noncomputable def support (i : Ray) := height C.box (W.faceDir i)

theorem local_table (s : Scale E R d) (per : (C.len : ℤ) ≤ 6*R+E) (i : Ray) :
    W.common i ∈ axes ∧ W.side i = vec (W.alongDir i) ∧
    W.common (before i) + W.common i = normal (W.alongDir i) ∧
    W.common (before i) - W.common i = axis (W.faceDir i) := by
  have t : before i + 1 = i := (show ∀ j : Ray, before j + 1 = j by decide +kernel) i
  have q := W.neighbors s per (before i)
  rw [t] at q
  have h : W.dir (before i) ≠ W.dir (i+1) :=
    fun e => (show ∀ j : Ray, before j ≠ j+1 by decide +kernel) i (W.dir.injective e)
  unfold common
  rw [t]
  exact table _ _ _ q (W.neighbors s per i) h

theorem doubled (s : Scale E R d) (per : (C.len : ℤ) ≤ 6*R+E) (i : Ray) (z : Site) :
    twice W.common i z = proj (normal (W.alongDir i)) z := by
  rw [twice,←proj_left,(W.local_table s per i).2.2.1]

theorem outward (s : Scale E R d) (per : (C.len : ℤ) ≤ 6*R+E) (i : Ray) (z : Site) :
    outer W.common i z = proj (axis (W.faceDir i)) z := by
  rw [←(W.local_table s per i).2.2.2,outer]
  simp only [proj,Prod.fst_sub,Prod.snd_sub]
  ring

theorem face_inj (s : Scale E R d) (per : (C.len : ℤ) ≤ 6*R+E) :
    Function.Injective W.faceDir := by
  intro i j e
  rcases W.oriented s per with f|b
  · simp only [faceDir,faceIndex,ite_eq_left (f _)] at e
    exact W.dir.injective e
  have n (k : Ray) : W.dir (k+1) ≠ W.dir k+1 := by
    intro eq
    have l := b k
    rw [eq] at l
    exact (show ∀ x : Ray, x ≠ x+1+1 by decide +kernel) _ l
  simp only [faceDir,faceIndex,ite_eq_right (n _)] at e
  exact (show ∀ x y : Ray, x+1 = y+1 → x = y by decide +kernel) i j (W.dir.injective e)

theorem support_sum (s : Scale E R d) (per : (C.len : ℤ) ≤ 6*R+E) :
    ∑ i, W.support i = C.box.total :=
  ((Equiv.ofBijective _ (W.face_inj s per).bijective_of_finite).sum_comp
    (height C.box)).trans (height_sum C.box)

noncomputable def depth (i : Ray) (z : Site) := W.support i - proj (axis (W.faceDir i)) z

theorem depth_nonneg (i : Ray) {z : Site} (h : z ∈ C.disk) : 0 ≤ W.depth i z :=
  sub_nonneg.mpr (highest (C.enclosed h) _)

theorem depth_eq (s : Scale E R d) (per : (C.len : ℤ) ≤ 6*R+E) (i : Ray) (z : Site) :
    drop W.common W.support i z = W.depth i z := by
  rw [drop,W.outward s per,depth]

end TriAPX.Stops
