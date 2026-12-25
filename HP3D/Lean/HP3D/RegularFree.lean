module

public import HP3D.RegularSupply

/-! All long intervals have positive emissions and both availability estimates simultaneously. The source row can choose the interval after any shift. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical
noncomputable section

variable {L : Limit} {χ C : ℝ} {lo hi : ℕ}

theorem Supply.window (s : Supply L χ C) :
    ∀ᶠ t in L.net, ∀ b n : ℕ, b+n ≤ t.len → t.span ≤ n →
      n ≤ 50 * emitted (sizes 1 (t.partWord b n)) := by
  filter_upwards [s.regular.1.long (by norm_num : (0:ℝ) < 1/500)] with t d
  intro b n e h
  have a := (abs_le.mp (d _ _ e h)).1
  have c := mul_le_mul_of_nonneg_left s.dense.le (Nat.cast_nonneg (α:=ℝ) n)
  have u : (n:ℝ) ≤ 50 * emitted (sizes 1 (t.partWord b n)) := by
    linarith only [a,c,Nat.cast_nonneg (α:=ℝ) n]
  exact_mod_cast u

def Many (lo : ℕ) (δ : ℝ) (l : List ℕ) :=
  (lo:ℝ)/1000 * emitted l ≤ slots 2 l + δ * emitted l ∧
  max 0 ((4*(lo:ℝ)-1000)/3000) * emitted l ≤ slots 3 l + δ * emitted l

theorem together {δ : ℝ} (e : 0 ≤ δ) {l : List ℕ}
    (a : (lo:ℝ)/1000 * emitted l ≤ slots 2 l + δ/2 * emitted l) : Many lo δ l := by
  have n := mul_nonneg e (Nat.cast_nonneg (α:=ℝ) (emitted l))
  have z : (4:ℝ)*slots 2 l ≤ 3*slots 3 l + emitted l := by exact_mod_cast free_triples l
  refine ⟨by linarith only [n,a],?_⟩
  rw [max_mul_of_nonneg _ _ (Nat.cast_nonneg _),zero_mul,max_le_iff]
  exact ⟨add_nonneg (Nat.cast_nonneg _) n,by linarith only [a,n,z]⟩

theorem abundant (a : Covers L lo hi) {δ : ℝ} (e : 0 < δ) :
    ∀ᶠ t in L.net, ∀ b n : ℕ, b+n ≤ t.len → t.span ≤ n →
      n ≤ 50 * emitted (sizes 1 (t.partWord b n)) ∧
      Many lo δ (sizes 1 (t.partWord b n)) := by
  obtain ⟨χ,C,s,z,_⟩ := a
  have u : 0 ≤ χ-C-lo/1000*χ := by linarith only [z]
  have p := s.regular.2.sub (s.regular.1.mul (lo/1000))
  filter_upwards [s.window,p.long (show 0 < δ/100 by positivity)] with t g f
  intro b n h k
  have y := g _ _ h k
  refine ⟨y,together e.le ?_⟩
  have d := (abs_le.mp (f _ _ h k)).1
  have q := mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) u
  have j := mul_le_mul_of_nonneg_left
    (show (n:ℝ) ≤ 50*emitted (sizes 1 (t.partWord b n)) by exact_mod_cast y) e.le
  linarith only [d,q,j]

end
end HP3D.Profile.Runs
