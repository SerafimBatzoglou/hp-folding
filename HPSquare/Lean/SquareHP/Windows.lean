module

public import SquareHP.Overlap

/-! The four numbered spacers of each block occupy one interval range.
    Overlap implies expense, so no separate overlap loss is needed. -/
@[expose] public section
namespace SquareHP.Rails
variable {n k : ℕ}

namespace RankList
variable (R : RankList n k)

theorem weak {i j : ℕ} (le : i ≤ j) (h : j < k) : R.atCol i ≤ R.atCol j := by
  rcases eq_or_lt_of_le le with e|lt
  · rw [e]
  · exact (R.strict i j lt h).le

def window (x y : ℕ) := Finset.Icc (R.holder x) (R.holder y)

theorem covers {x y i : ℕ} (a : R.Holds (R.holder x) x) (b : R.Holds (R.holder y) y)
    (m : i ∈ R.window x y) :
    i+1 < k ∧ R.atCol i ≤ y ∧ x < R.atCol (i+1) := by
  obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp m
  have h := b.1
  exact ⟨by omega,(R.weak hi (by omega)).trans b.2.1,
    a.2.2.trans_le (R.weak (Nat.add_le_add_right lo 1) (by omega))⟩

end RankList

/-- Base is the zero-based spacer at the join from the left guard to the
    program. Number marks within a block by 0,1,2,3. -/
def codePos (base g j u : ℕ) := base + (18+33*j+u)*g

theorem code_sep {base g j l : ℕ} (h : j < l) :
    codePos base g j 3 + (l-j)*g ≤ codePos base g l 0 := by
  unfold codePos
  rw [Nat.add_assoc,← Nat.add_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right g (by omega)) _

namespace Grid
variable (G : Grid n k) (r : Fin 5) (base g : ℕ)

def marks (j : ℕ) := (G r).window (codePos base g j 0) (codePos base g j 3)

def Framed (t : ℕ) : Prop := ∀ j, j ≤ t → ∀ u, u ≤ 3 →
    (G r).Holds ((G r).holder (codePos base g j u)) (codePos base g j u)

theorem crowded {t : ℕ} (frame : G.Framed r base g t) {j l i : ℕ}
    (jl : j < l) (lt : l ≤ t) (a : i ∈ G.marks r base g j) (b : i ∈ G.marks r base g l) :
    (l-j)*g ≤ G.cost i := by
  have u := (G r).covers (frame j (by omega) 0 (by decide)) (frame j (by omega) 3 le_rfl) a
  have v := (G r).covers (frame l lt 0 (by decide)) (frame l lt 3 le_rfl) b
  have sep := code_sep (base := base) (g := g) jl
  have h : (G r).skipped i ≤ G.cost i :=
    Finset.single_le_sum (f := fun x => (G x).skipped i) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ r)
  unfold RankList.skipped at h
  omega

noncomputable def lost (t : ℕ) :=
  (Finset.range (t+1)).filter fun j => g ≤ 4*G.charge (G.marks r base g j)

theorem lost_size {t : ℕ} (frame : G.Framed r base g t) :
    (G.lost r base g t).card * g ≤ 20*(n-k) := by
  apply G.overlap_budget (U := G.marks r base g)
  · intro j hj i hi
    have a := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    have h := (G r).covers (frame j (by omega) 0 (by decide)) (frame j (by omega) 3 le_rfl) hi
    exact Finset.mem_range.mpr (by omega)
  · intro j hj
    exact (Finset.mem_filter.mp hj).2
  · intro j _ l hl jl i x y
    have a := Finset.mem_range.mp (Finset.mem_filter.mp hl).1
    exact G.crowded r base g frame jl (by omega) x y

theorem separate {t : ℕ} (frame : G.Framed r base g t) {j l : ℕ} (jl : j < l) (lt : l ≤ t)
    (live : j ∉ G.lost r base g t) :
    Disjoint (G.marks r base g j) (G.marks r base g l) := by
  apply Finset.disjoint_left.mpr
  intro i x y
  have a := G.crowded r base g frame jl lt x y
  have b : G.cost i ≤ G.charge (G.marks r base g j) :=
    Finset.single_le_sum (f := G.cost) (fun _ _ => Nat.zero_le _) x
  have c := Nat.mul_le_mul_right g (show 1 ≤ l-j by omega)
  rw [one_mul] at c
  exact live (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by omega⟩)

end Grid
end SquareHP.Rails
