module

public import FccHP.RepeatCostOffset

/-! Recover the exact indexing function used for global edge and vertex names. -/
@[expose] public section
namespace FccHP.RepeatCost
open Port (endpoint Fast)
open Program NPComplete.CookLevin Tripartite Graded
open Format (Input)
open Column (reindex Read Family)
open Scan (cell flag)
open Iterate (Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k m n : S → ℕ} {N M K A B D : ℕ} {v l : S → ℕ} {T W : ℕ} {R : ℚ}
variable {g t : S → Fin K → ℕ} {H : ∀ s i, Tripartite (Fin (t s i)) (g s i)}

theorem numbered {A : Type} [Fintype A] [DecidableEq A]
    (xs : List A) (full : ∀ a, a ∈ xs) (len : xs.length = N) (card : Fintype.card A = N)
    (x : A) (k : ℕ) (h : xs[k]? = some x) :
    (listNumber xs full len card x).val = k := by
  subst N
  obtain ⟨p,rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact congrArg Fin.val ((listNumber xs full rfl card).apply_symm_apply ⟨k,p⟩)

def rank (c w : Fin K → ℕ) (i : Fin K) (j k : ℕ) :=
  offset (fun d => c d * w d) i + (j*w i+k)

theorem atRank (c w : Fin K → ℕ) (i : Fin K) (j : Fin (c i)) (k : Fin (w i)) :
    (numberedList c w)[rank c w i j.val k.val]? = some ⟨⟨i,j⟩,k⟩ := by
  let h := fun i : Fin K => fun j : Fin (c i) =>
    List.ofFn (fun k : Fin (w i) => (⟨⟨i,j⟩,k⟩ : TripleID c w))
  let f := fun i => (List.ofFn (h i)).flatten
  have b : (h i j)[k.val]? = some ⟨⟨i,j⟩,k⟩ := by simp [h]
  have x := join (h i) j k.val _ b
  have e : offset (fun a => (h i a).length) j = j.val*w i := by
    simp [offset,h,← Finset.mem_Iio]
  rw [e] at x
  have y := join f i (j.val*w i+k.val) _ x
  have z (a : Fin K) : (f a).length = c a * w a := by
    simp [f,h,List.length_flatten,List.map_ofFn,Function.comp_def]
  simp only [z] at y
  exact y

end FccHP.RepeatCost
