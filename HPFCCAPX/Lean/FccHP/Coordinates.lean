module

public import FccHP.Passage

/-! On each of the two adjacent strips the actual grid rows agree
with the coordinates relative to the shared center. -/
@[expose] public section
namespace FccHP.Fold.Rising
variable {w : Word} {f : Fold w} {x d v p q : Site} {l u : ℤ → ℤ}
  {N k : ℕ} {z t : ℤ} (a : f.Rising x d v p q N k l u)

theorem upper_coords (mz : Deep N z) (mt : Deep N t) (h : Successive l u z t) (j : ℤ) :
    a.slab.top.Coordinates (middle x d v p l z j) d v p (t-z) t (z+1) (fun r => t-r) := by
  have lt := h.lt
  refine ⟨by omega,rfl,by simp,fun i e => by omega,?_⟩
  intro i hi y
  have g := a.upper_point mz mt h (r := t-z-i) (by omega) (by omega) j
  rw [show z+(t-z-i) = t-i by omega] at g
  constructor
  · rintro ⟨m,rfl⟩
    exact ⟨m-j,by rw [← g,show j+(m-j) = m by omega]⟩
  · rintro ⟨m,rfl⟩
    exact ⟨j+m,(g m).symm⟩

theorem lower_coords (mz : Deep N z) (mt : Deep N t) (h : Successive l u z t) (j : ℤ) :
    a.slab.bottom.Coordinates (middle x d v p l t j) (-d) (-v) (-p) (t-z) z (t-1)
      (fun r => z+r) := by
  have lt := h.lt
  refine ⟨by omega,rfl,by simp,fun i e => by omega,?_⟩
  intro i hi y
  have g := a.lower_point mz mt h (r := t-z-i) (by omega) (by omega) j
  rw [show t-(t-z-i) = z+i by omega] at g
  constructor
  · rintro ⟨m,rfl⟩
    exact ⟨j-m,by rw [← g,show j-(j-m) = m by omega]⟩
  · rintro ⟨m,rfl⟩
    exact ⟨j-m,(g m).symm⟩

end FccHP.Fold.Rising
