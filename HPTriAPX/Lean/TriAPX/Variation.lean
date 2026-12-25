module
public import TriAPX.Palette

/-! Sum of the three axial widths is at most the length of a closed
unit walk. We count only positive changes along each coordinate. -/
@[expose] public section
namespace TriAPX
open Finset

def gain (g : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ i ∈ range n, max (g (i+1) - g i) 0

theorem gain_step (g : ℕ → ℤ) (n : ℕ) :
    gain g (n+1) = gain g n + max (g (n+1)-g n) 0 := sum_range_succ _ _

theorem gain_between (g : ℕ → ℤ) {i j : ℕ} (ij : i ≤ j) :
    gain g i ≤ gain g j ∧ g j - g i ≤ gain g j - gain g i := by
  induction ij with
  | refl => omega
  | @step n _ ih => rw [Nat.succ_eq_add_one,gain_step]; omega

theorem gain_closed {g : ℕ → ℤ} {n i j : ℕ}
    (loop : g n = g 0) (hi : i ≤ n) (hj : j ≤ n) :
    g j - g i ≤ gain g n := by
  have a : gain g 0 = 0 := by simp [gain]
  have := gain_between g (Nat.zero_le j)
  have := gain_between g (Nat.zero_le i)
  have := gain_between g hi
  have := gain_between g hj
  rcases le_total i j with h|h
  · have := gain_between g h
    omega
  have := gain_between g h
  omega

structure Circuit where
  p : ℕ → Site
  len : ℕ
  pos : 0 < len
  loop : p len = p 0
  step : ∀ i < len, Adj (p i) (p (i+1))
  simple : ∀ i < len, ∀ j < len, p i = p j → i = j

namespace Circuit
variable (C : Circuit)

def rim := (range C.len).image C.p

theorem nonempty : C.rim.Nonempty :=
  ⟨C.p 0,mem_image_of_mem _ (mem_range.mpr C.pos)⟩

theorem width {g : Site → ℤ} {a b : ℤ} (r : span C.rim g a b) :
    b-a ≤ gain (g ∘ C.p) C.len := by
  obtain ⟨x,hx,ex⟩ := r.2.1
  obtain ⟨y,hy,ey⟩ := r.2.2
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  rw [←ex,←ey]
  exact gain_closed (g := g ∘ C.p) (congrArg g C.loop)
    (mem_range.mp hi).le (mem_range.mp hj).le

def diag (z : Site) := z.1-z.2

theorem gains {n : ℕ} (le : n ≤ C.len) :
    gain (Prod.fst ∘ C.p) n + gain (Prod.snd ∘ C.p) n + gain (diag ∘ C.p) n =
      n + (C.p n).1 - (C.p 0).1 := by
  induction n with
  | zero => simp [gain]
  | succ n ih =>
    have h := C.step n le
    have q := ih (by omega)
    simp only [Adj,dirs,mem_insert,mem_singleton,Prod.ext_iff,Prod.fst_sub,Prod.snd_sub] at h
    rw [gain_step,gain_step,gain_step]
    simp only [Function.comp_apply,diag,Int.natCast_succ]
    omega

theorem perimeter {a b c d l h : ℤ} (r : Bounds C.rim a b c d l h) :
    b-a + (d-c) + (h-l) ≤ C.len := by
  have u := C.width r.horizontal
  have v := C.width r.vertical
  have w := C.width (g := diag) r.diagonal
  have e := C.gains le_rfl
  rw [C.loop] at e
  omega

end Circuit
end TriAPX
