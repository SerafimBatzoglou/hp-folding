module

public import SquareFold.RowGraph

/-! Recover a binary answer deterministically. The machine proof must
tabulate the value functions. Unfolding them recursively repeats work. -/
@[expose] public section
namespace SquareFold.Sweep
open SquareHP CubicHP.Machine

variable {w : Word} {H : ℕ} {r : ℕ → Row w} {p : Idx w → ℕ × ℕ}

def height (r : ℕ → Row w) (H : ℕ) (i : Idx w) :=
  ∑ y ∈ Finset.range H, if (r y i).here then y else 0

def extract (r : ℕ → Row w) (H : ℕ) (i : Idx w) :=
  let y := height r H i
  ((r y i).x,y)

theorem Records.extract_eq (a : Records r H p) : extract r H = p := by
  funext i
  have eq : height r H i = (p i).2 := by
    rw [height,Finset.sum_eq_single_of_mem (p i).2 (Finset.mem_range.mpr (a.band i).2)]
    · exact ite_eq_left (a.atRow i)
    intro y b ne
    rw [ite_eq_right (fun h => ne ((a.here _ (Finset.mem_range.mp b).le i).mp h).symm)]
  simp only [extract,eq,a.column]

namespace Code

def result (w : Word) (K : ℕ) := sites (extract (rows w K (search w K)) (side w))

theorem result_legal (w : Word) (K : ℕ) : legal w (result w K) := by
  obtain ⟨p,d,l,_⟩ := (search_best w K).dominates
  rwa [result,d.extract_eq]

theorem dominates (w : Word) (K : ℕ) (q : Idx w → Site) (l : legal w q) (t : Thin q K) :
    contacts w q ≤ contacts w (result w K) := by
  obtain ⟨p,d,_,g⟩ := (search_best w K).dominates
  rw [result,d.extract_eq]
  exact g _ l t

def draw (w : Word) (K : ℕ) := asFold (result w K) (result_legal w K)

def answer (K : ℕ) (w : Word) := Binary.encode (draw w K)

/-- This condition may be witnessed separately for different ranges. -/
def Enough (K : ℕ) :=
  ∀ w, ∃ q, legal w q ∧ Thin q K ∧ 69*optimum w ≤ 200*contacts w q

theorem rounded {K : ℕ} (ok : Enough K) (w : Word) :
    ∃ f : Fold w, Binary.decode w (answer K w) = some f ∧ legal w f.pos ∧
      (69*optimum w+199)/200 ≤ contacts w f.pos := by
  obtain ⟨q,l,t,h⟩ := ok w
  have d := dominates w K q l t
  refine ⟨Binary.normalized (draw w K),Binary.roundtrip _,walk_ok _,?_⟩
  rw [contacts_score,Binary.preserves,← contacts_score]
  change _ ≤ contacts w (result w K)
  omega

theorem certified {K : ℕ} (ok : Enough K) (time : Poly input binary (answer K)) :
    Certified := by
  refine ⟨answer K,time,fun w => ?_⟩
  obtain ⟨f,e,a,b⟩ := rounded ok w
  refine ⟨f,e,a,fun q l => ?_⟩
  change 69 * contacts w (asFold q l).pos ≤ _
  rw [contacts_score]
  have := (asFold q l).le_optimum
  omega

end Code
end SquareFold.Sweep
