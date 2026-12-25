module

public import SquareFold.FlagCredit
public import SquareFold.TokenTips

/-! In one reading mark a potential flag whenever an X tip is
immediately preceded by a Y and not immediately followed by a Y.
Only a subset of these tips need actually be flagged. -/
@[expose] public section
namespace SquareFold.Units
open Alignment (tips)

def exposedTips (s t : Finset ℤ) := (tips s).filter fun x => x-1 ∈ t ∧ x+1 ∉ t

variable {s t R : Finset ℤ}

theorem tip_cap (sub : R ⊆ marks s t) (ends : R ⊆ tips s) :
    R.card + (both s t).card + (short s t).card ≤ (marks s t).card := by
  have e : R ⊆ seconds s t ∪ long s t := by
    intro x h
    have mark := sub h
    have np := (Finset.mem_sdiff.mp (ends h)).2
    apply Finset.mem_union.mpr
    by_cases a : x-2 ∈ pairs s
    · exact Or.inl (Finset.mem_filter.mpr ⟨mark,a⟩)
    exact Or.inr (solo_sub (Finset.mem_filter.mpr ⟨mark,a,np⟩))
  have k := (Finset.card_le_card e).trans (Finset.card_union_le _ _)
  have := seconds_count s t
  have := total s t
  omega

theorem before_cap (sub : R ⊆ marks s t) (gap : ∀ x ∈ R, x-2 ∉ s) :
    R.card + (both s t).card + (short s t).card ≤ (marks s t).card := by
  have e : R ⊆ both s t ∪ long s t := by
    intro x h
    have a := gap x h
    have fst : x ∈ firsts s t := Finset.mem_filter.mpr ⟨sub h,fun i => a (start i)⟩
    apply Finset.mem_union.mpr
    by_cases u : x ∈ pairs s ∧ x+2 ∈ marks s t
    · exact Or.inl (Finset.mem_filter.mpr ⟨fst,u⟩)
    exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨fst,u⟩,a⟩)
  have k := (Finset.card_le_card e).trans (Finset.card_union_le _ _)
  have := total s t
  omega

theorem flag_caps (h : R ⊆ exposedTips s t) :
    let u := reflect (-1) t
    R.card + (both s u).card + (short s u).card ≤ (marks s u).card ∧
    R.card + (both u s).card + (short u s).card ≤ (marks s u).card := by
  let u := reflect (-1) t
  have hit : R ⊆ marks s u := by
    intro x j
    obtain ⟨a,b,_⟩ := Finset.mem_filter.mp (h j)
    exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp a).1,
      reflected.mpr (by rwa [show -1- -x=x-1 by omega])⟩
  have l := tip_cap hit (fun _ a => (Finset.mem_filter.mp (h a)).1)
  have r : reflect 0 R ⊆ marks u s := by
    intro x j
    have z : -x ∈ R := by simpa using reflected.mp j
    obtain ⟨i,t⟩ := Finset.mem_filter.mp (hit z)
    exact Finset.mem_filter.mpr ⟨by simpa using t,i⟩
  have g : ∀ x ∈ reflect 0 R, x-2 ∉ u := by
    intro x j v
    have z : -x ∈ R := by simpa using reflected.mp j
    apply (Finset.mem_filter.mp (h z)).2.2
    have z' := reflected.mp v
    rwa [show -1-(x-2)= -x+1 by omega] at z'
  have k := before_cap r g
  rw [reflect_card,marks_symm u s] at k
  exact ⟨l,k⟩

theorem flag_matrix (h : R ⊆ exposedTips s t) {i : ℤ} (lo : 3 < i) (count : i ≤ R.card) :
    i*(i-3) ≤ (matrix s (reflect (-1) t)).credit := by
  let u := reflect (-1) t
  obtain ⟨l,k⟩ := flag_caps h
  apply (matrix s u).flag_credit lo
  · change i ≤ ((marks s u).card:ℤ) - (both s u).card - (short s u).card
    unfold u
    omega
  change i ≤ ((marks s u).card:ℤ) - (both u s).card - (short u s).card
  unfold u
  omega

end SquareFold.Units
