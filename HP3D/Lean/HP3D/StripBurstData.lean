module

public import HP3D.StripBurstMasks

/-! Physical shape descriptions for the shared ordinary-row proofs. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles

namespace Detour.Library

namespace Burst
open Train

structure Shape where
  i : ℕ
  n : ℕ
  base : ℕ
  shift : ℕ
  bits : ℕ
  links : ℕ

namespace Shape

def checked (s : Shape) : Bool :=
  decide (s.i<1490 ∧ (entry s.i).count=s.n ∧ s.n ≤ 23 ∧
    (face s.i).meter=s.n+1+s.base ∧ masks s.i s.shift=s.bits)

def fits (s : Shape) (u : Flags) : Bool :=
  decide (u.length=s.n ∧ code u%2^s.shift=0) && s.bits.testBit (code u/2^s.shift)

theorem valid {s : Shape} (a : s.checked) {u : Flags} (f : s.fits u) :
    u.length=(entry s.i).count ∧ u.length ≤ 27 ∧ available s.i u 0 := by
  simp only [checked,decide_eq_true_eq] at a
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at f
  have k := f.1.1.trans a.2.1.symm
  exact ⟨k,by omega,masks_ok k f.1.2 (by rw [a.2.2.2.2];exact f.2)⟩

theorem normalize {s : Shape} (a : s.checked) : prepaid s.i=s.base := by
  simp only [checked,decide_eq_true_eq] at a
  unfold prepaid
  omega

/-- Seven low bits store the number of crossing contacts. The high
bit forces a positive exit. Value 255 disables an entry altogether. -/
def field (s : Shape) (k : ℕ) := (s.links >>> (8*k))%256

def compatible (s t : Shape) (d : ℕ) : Bool :=
  decide (d=255 ∨
    (((face s.i).y=0 ∧ (face t.i).x=0) ∨
     (2 ≤ (face s.i).y ∧ (face s.i).y ≤ 3 ∧ 2 ≤ (face t.i).x ∧ (face t.i).x ≤ 3)) ∧
    ((face s.i).y < (face t.i).x → 128 ≤ d) ∧
    (face s.i).meter + d%128 ≤ 384 ∧
    d%128 ≤ (face s.i).across (face t.i))

theorem linked {s t : Shape} {d : ℕ} {x : Bool}
    (a : s.checked) (b : t.checked) (g : compatible s t d)
    (k : d≠255) (l : 128 ≤ d → x=true) :
    Join s.i t.i x (d%128) := by
  simp only [checked,compatible,decide_eq_true_eq] at a b g
  obtain ⟨w,h,u,p⟩ := g.resolve_left k
  refine ⟨a.1,b.1,⟨by unfold Bend.allowed; omega,by simp,?_⟩,u,p⟩
  intro m
  have : x=true := l (h (by omega))
  simp [this]

def test (s : Shape) (ts : List Shape) :=
  (List.range ts.length).all fun k =>
    match ts[k]? with
    | some t => s.compatible t (s.field k)
    | none => false

theorem connection {s t : Shape} {k : ℕ} {ts : List Shape}
    (a : s.test ts) (e : ts[k]?=some t) : s.compatible t (s.field k) := by
  have l : k<ts.length := by
    by_contra m
    simp [List.getElem?_eq_none (by omega : ts.length≤k)] at e
  have f := List.all_eq_true.mp a k (List.mem_range.mpr l)
  simpa only [e] using f

end Shape
end Burst

end Detour.Library
end HP3D.Profile.Runs.Strip
