module

public import FccHP.NormalizeRules

/-! Every original satisfying assignment lifts with all port predicates satisfied. -/
@[expose] public section
namespace FccHP.Normalize
open Expander Mix Power
variable {V X I A : Type} {m n N r D : ℕ}

variable (S : Source V A m N)

variable [DecidableEq V] [DecidableEq A]

theorem link_ok (f : V → A) (yes : ∀ i, S.graph.holds f i)
    (x : Copy m N) (i : Fin degree) :
    (graph S).holds (replicated S f) (x,true,true,false,true,i) := by
  obtain ⟨⟨j,b⟩|k,rfl⟩ := (idx m N).surjective x
  · cases b
    · apply (link_holds S _ j i).mpr
      unfold replicated
      rw [head_owner,tail_owner]
      exact yes j
    · change original S (idx m N (.inl (j,true))) _ = 1
      simp [original]
  · change original S (idx m N (.inr k)) _ = 1
    simp [original]

theorem copy_ok (f : V → A) (e : Low m N) :
    (graph S).holds (replicated S f) (comparePort e) := by
  rw [compare_holds]
  exact congrArg f (common (owner S) Mix.global e).symm

theorem complete (f : V → A) (yes : ∀ i, S.graph.holds f i) :
    ∀ e, (graph S).holds (replicated S f) e := by
  rintro ⟨x,a,b,c,d,i⟩
  cases a <;> cases b <;> cases c <;> cases d <;> first
    | rfl
    | exact link_ok S f yes x i
    | exact copy_ok S f (x,i)

def failed (u : Copy m N → A) :=
  Finset.univ.filter fun i => S.graph.test i (u (head i),u (tail i)) ≠ 1

theorem failed_cost (u : Copy m N → A) :
    (failed S u).card ≤ ((graph S).bad u).card := by
  refine Finset.card_le_card_of_injOn (fun i => link i 0) ?_ ?_
  · intro i h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun p => (Finset.mem_filter.mp h).2 ((link_holds S u i 0).mp p)⟩
  intro i _ j _ h
  exact congrArg Prod.fst (Sum.inl.inj ((idx m N).injective (congrArg Prod.fst h)))

theorem broken_cost (u : Copy m N → A) :
    (broken u (equality S)).card ≤ ((graph S).bad u).card := by
  refine Finset.card_le_card_of_injOn comparePort ?_ ?_
  · intro e h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun p => (Finset.mem_filter.mp h).2 ((compare_holds S u e).mp p)⟩
  intro e _ g _ h
  exact Prod.ext (congrArg (fun x : High m N => x.1) h) (congrArg (fun x : High m N => x.2.2.2.2.2) h)

end FccHP.Normalize
