module

public import HP3D.TubeWing

/-! Track the designated positions across either orientation of a split, including the common H at the junction. -/
@[expose] public section
namespace HP3D.Profile.Runs.Returns
open Finset Filter Topology
open scoped Classical


namespace Tube
open Grid Lower FccHP

variable {p q l : List Block} {τ : ℕ → Prop} {a b n : ℕ}

theorem backwards_append (p q : List Block) :
    backwards (p++q) = backwards q ++ backwards p := by simp [backwards]

theorem backwards_backwards (p : List Block) : backwards (backwards p) = p := by
  induction p with
  | nil => rfl
  | cons r p ih =>
    rw [backwards_cons,backwards_append,ih]
    rfl

theorem gaps_append (p q : List Block) : gaps (p++q) = gaps p ++ gaps q := by
  simp [gaps]

theorem block_span (p : List Block) (r : Block) (q : List Block) :
    Lower.span (gaps (p++r::q)) =
      Lower.span (gaps p)+(r.1+r.2+2)+Lower.span (gaps (backwards q)) := by
  rw [gaps_backwards,span_rev,gaps_append,span_append,
    show gaps (r::q) = [r.1,r.2] ++ gaps q by rfl,span_append,
    show Lower.span [r.1,r.2] = r.1+r.2+2 by simp [Lower.span,body]; omega]
  omega

theorem Supports.take (h : Supports τ a (p++q)) : Supports τ a p := by
  intro i le e
  apply h
  · rw [gaps_append,span_append]; omega
  rw [gaps_append,seam]
  rcases le.eq_or_lt with rfl|f
  · rw [Lower.span,List.getElem?_append_right le_rfl,Nat.sub_self]
    cases gaps q <;> rfl
  rw [core_split,List.getElem?_append_left f] at e
  exact (List.getElem?_append_left f).trans e

theorem Supports.turn (h : Supports τ a l) (len : n = a+Lower.span (gaps l)+b) :
    Supports (fun i => τ (n-i)) b (backwards l) := by
  unfold Supports
  rw [gaps_backwards,span_rev,core_rev]
  intro i le e
  rw [List.getElem?_reverse (by rw [core_length]; omega),core_length,
    show Lower.span (gaps l)+1-1-i = Lower.span (gaps l)-i by omega] at e
  rw [show n-(b+i) = a+(Lower.span (gaps l)-i) by omega]
  exact h _ (Nat.sub_le ..) e

theorem Supports.last (h : Supports τ a (p++q)) (len : n = a+Lower.span (gaps (p++q))+b) :
    Supports (fun i => τ (n-i)) b (backwards q) := by
  have s := h.turn len
  rw [backwards_append] at s
  exact s.take

theorem Good.split {r : Block} (h : Good (p++r::q)) :
    Good p ∧ (0 < r.1 ∧ 0 < r.2) ∧ Good (backwards q) := by
  refine ⟨fun _ i => h _ (List.mem_append_left _ i),h r (by simp),Good.back ?_⟩
  exact fun _ i => h _ (List.mem_append_right _ (List.mem_cons_of_mem _ i))

end Tube

end HP3D.Profile.Runs.Returns
