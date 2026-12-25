module

public import SquareHP.BlankLength
import Mathlib.Tactic.Linarith

/-! A finite test for free pieces and the resulting sharper loss term. -/
@[expose] public section
namespace SquareHP.Strip.Frames
variable {ι : Type} [DecidableEq ι] {I D F B : Finset ι} {n : ι → ℕ} {r : ι → ℕ → ℤ}
  {p : ι → ℕ → Site} {v : ι → Site} {Q Z e a : ℤ}
  {S : ι → Section} {width : ι → ℤ}

def free (B F D : Finset ι) (S : ι → Section) (a : ℤ) :=
  (B \ D).filter fun i =>
    Disjoint (Finset.Ico (S i).lo (S i).hi) (F.biUnion (kept D S a))

theorem live_free {i : ι} (h : i ∈ free B F D S a) : i ∈ B ∧ i ∉ D :=
  Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1

theorem meets {i : ι} (m : i ∈ B) (w : i ∉ D) (g : i ∉ free B F D S a) :
    ∃ k ∈ F, k ∉ D ∧ ∃ x ∈ Finset.Ico (S i).lo (S i).hi, x ∈ (S k).Trim a := by
  have c : ¬Disjoint (Finset.Ico (S i).lo (S i).hi) (F.biUnion (kept D S a)) :=
    fun h => g (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨m,w⟩,h⟩)
  obtain ⟨x,u,z⟩ := Finset.not_disjoint_iff.mp c
  obtain ⟨k,b,t⟩ := Finset.mem_biUnion.mp z
  by_cases v : k ∈ D
  · simp [kept,v] at t
  exact ⟨k,b,v,x,u,by simpa only [kept,ite_eq_right v] using t⟩

structure SmallPieces (B I D : Finset ι) (S : ι → Section)
    (n : ι → ℕ) (r : ι → ℕ → ℤ) (p : ι → ℕ → Site) (Q Z e : ℤ) : Prop where
  sub : B ⊆ I
  wide : ∀ i ∈ B, i ∉ D → 119*Z+60*e ≤ (S i).hi-(S i).lo
  within : ∀ i ∈ B, i ∉ D → -e ≤ (S i).lo ∧ (S i).hi ≤ Q+e
  size : ∀ i ∈ B, i ∉ D → 17*Z ≤ 2*(S i).radius
  cover : ∀ i ∈ B, i ∉ D → (S i).Covered (n i) (r i) (p i)

theorem count_bound {f d : ℕ} {u : ℤ} (pos : 0 < Z) (h : u ≤ 4001*Z+689*Z*d)
    (m : 119*Z*f ≤ 5*u) : f ≤ 169+29*d := by
  have k : 0 ≤ Z*(d:ℤ) := mul_nonneg pos.le (by omega)
  have : (f:ℤ) ≤ 169+29*(d:ℤ) := by
    apply le_of_mul_le_mul_left _ pos
    linarith only [m,h,k,pos]
  omega

theorem free_count (H : Frames F I D S width n r p Q Z e)
    (G : Packing I D n r p v Q Z e) (C : SmallPieces B I D S n r p Q Z e)
    (pos : 0 ≤ e) (small : 7*e < 2*Z)
    (large : 120*e < a) (trim : 2*e+2*a*F.card ≤ Z) (length : 0 ≤ Q) :
    (free B F D S a).card ≤ 169+29*D.card := by
  have alive (i) (m : i ∈ free B F D S a) : i ∈ I ∧ i ∉ D :=
    ⟨C.sub (live_free m).1,(live_free m).2⟩
  apply count_bound (by omega : 0 < Z) (H.budget G pos small large trim length)
  apply G.free_budget (S := S) pos small alive
    (fun i m => C.cover i (live_free m).1 (live_free m).2)
    (fun i m => C.size i (live_free m).1 (live_free m).2) _
    (fun i m => C.wide i (live_free m).1 (live_free m).2)
  intro i m x b
  have h := C.within i (live_free m).1 (live_free m).2
  have := Finset.mem_Ico.mp b
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_Ico.mpr (by omega),
    Finset.disjoint_left.mp (Finset.mem_filter.mp m).2 b⟩

end SquareHP.Strip.Frames
