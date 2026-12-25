module

public import SquareFold.Centers

/-! A cut may use an arbitrary subset of either arm. Its paths
still earn their price on the full selection used in the comparison. -/
@[expose] public section
namespace SquareFold.Sites
open SquareHP SquareFold.Units

variable {s t S T : Finset ℤ} {n : ℤ} {P : ℤ → Prop}
  {w : Word} {c : ℕ} {A B : Finset (Idx w)}

theorem Frame.restrict (f : Frame s t n P) (l : S ⊆ s) (r : T ⊆ t) : Frame S T n P := by
  have e : carrier S T ⊆ carrier s t := by
    intro u h
    exact carrier_iff.mpr ((carrier_iff.mp h).imp (@l _) (@r _))
  have g := Finset.union_subset_union l r
  exact ⟨fun _ i => f.hit _ (e i),f.shift,fun _ i _ j => f.color _ (g i) _ (g j),
    fun _ i _ j => f.spread _ (e i) _ (e j),f.even,f.pos⟩

theorem subset_placed (rev : Bool) (l : A ⊆ (arms w c).1) (r : B ⊆ (arms w c).2) :
    Drawing.Placed c rev A B := by
  have f : Frame (X rev A) (Y rev B) (board rev (selected w c)).n
      (board rev (selected w c)).hit :=
    (selected_frame w c rev).restrict (Finset.image_mono _ l)
      (Finset.image_mono _ (Finset.image_mono _ r))
  intro i _ hi
  unfold Drawing.bill at hi ⊢
  rw [amount] at hi ⊢
  exact (f.routing.send i.1).place (k := i.2) f hi

theorem subset_witness (rev : Bool) (l : A ⊆ (arms w c).1) (r : B ⊆ (arms w c).2) :
    ∃ f : Fold w, ∀ m, runPrice rev A B (score c f) m :=
  Drawing.common_fold c _ _ _ (subset_placed rev l r)

theorem nonnegative {rev : Bool} {v : ℤ} (d : Disjoint A B)
    (h : runPrice rev A B v false) : 0 ≤ K A B v := by
  have g : perCut rev A B v 2 (fun _ => 0) := cut_le _ _ _ false h
  have z := price_bound _ _ _ d g
  rw [Finset.sum_const_zero,zero_add] at z
  exact le_trans (by positivity) z

end SquareFold.Sites
