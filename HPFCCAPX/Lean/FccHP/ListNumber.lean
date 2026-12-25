module

public import FccHP.BatchCount

/-! Construct an explicit equivalence using finite list search
and indexed reading. Cardinality alone is only used in the proof. -/
@[expose] public section
namespace FccHP.Tripartite

def listNumber {A : Type} [Fintype A] [DecidableEq A] {n : ℕ}
    (xs : List A) (full : ∀ a, a ∈ xs) (len : xs.length = n)
    (size : Fintype.card A = n) : A ≃ Fin n := by
  subst n
  have h (a : A) := List.idxOf_lt_length_iff.mpr (full a)
  have sur : Function.Surjective xs.get := fun a => ⟨_,List.idxOf_get (h a)⟩
  have bij := (Fintype.bijective_iff_surjective_and_card xs.get).mpr
    ⟨sur,by rw [Fintype.card_fin,size]⟩
  exact ⟨fun a => ⟨xs.idxOf a,h a⟩,xs.get,fun a => List.idxOf_get (h a),
    fun i => bij.1 (List.idxOf_get (h (xs.get i)))⟩

abbrev TripleID {J : ℕ} (copies count : Fin J → ℕ) :=
  Σ a : (Σ i, Fin (copies i)), Fin (count a.1)

def numberedList {J : ℕ} (copies count : Fin J → ℕ) : List (TripleID copies count) :=
  (List.ofFn fun i : Fin J =>
    (List.ofFn fun j : Fin (copies i) =>
      List.ofFn fun x : Fin (count i) => (⟨⟨i,j⟩,x⟩ : TripleID copies count)).flatten).flatten

theorem numbered_full {J : ℕ} (copies count : Fin J → ℕ) :
    ∀ a, a ∈ numberedList copies count := by
  rintro ⟨⟨i,j⟩,x⟩
  apply List.mem_flatten.mpr
  refine ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,?_⟩
  apply List.mem_flatten.mpr
  refine ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,?_⟩
  exact List.mem_ofFn.mpr ⟨x,rfl⟩

theorem numbered_length_eq {J : ℕ} (copies count : Fin J → ℕ) :
    (numberedList copies count).length = ∑ i, copies i * count i := by
  simp [numberedList,List.length_flatten,List.map_ofFn,List.sum_ofFn,Function.comp_def]

end FccHP.Tripartite
