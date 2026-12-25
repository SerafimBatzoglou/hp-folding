module

public import SquareHP.LocalRank

/-! An ordered family of columns uses distinct local ranks on each row.
    Fixing the order on the first row fixes the order on every row. -/
@[expose] public section
namespace SquareHP.Rails.Size.Program
variable {s : Size} (B : s.Program) (f : Fold B.schedule.tape.word)
  {ι : Type}

/-- Use physical row numbers, including both the first and the last.
    The functions outside this interval are unrestricted. -/
structure Aligned (I : Finset ι) (v : ι → ℕ → HPos B.schedule.tape.word) (lo hi : ℕ) : Prop where
  row : ∀ i ∈ I, ∀ t, lo ≤ t → t ≤ hi → B.lineNo (v i t) = t
  edge : ∀ i ∈ I, ∀ t, lo ≤ t → t < hi → f.graph.Adj (v i t) (v i (t+1))
  disjoint : ∀ i ∈ I, ∀ j ∈ I, ∀ t, lo ≤ t → t ≤ hi → v i t = v j t → i = j

namespace Aligned
variable {B f} {I : Finset ι} {v : ι → ℕ → HPos B.schedule.tape.word}
  {lo hi : ℕ} (h : B.Aligned f I v lo hi)
include h

theorem rank_inj {t : ℕ} (a : lo ≤ t) (b : t ≤ hi) :
    Set.InjOn (fun i => B.loc (v i t)) (↑I) := by
  intro i u j w eq
  exact h.disjoint _ u _ w _ a b
    (B.loc_inj ((h.row i u t a b).trans (h.row j w t a b).symm) eq)

theorem order {i j : ι} (u : i ∈ I) (w : j ∈ I) (t : ℕ) (a : lo ≤ t) (b : t ≤ hi) :
    B.loc (v i lo) < B.loc (v j lo) ↔ B.loc (v i t) < B.loc (v j t) := by
  by_cases ne : i = j
  · simp [ne]
  have diff (r : ℕ) (x : lo ≤ r) (y : r ≤ hi) : v i r ≠ v j r :=
    fun e => ne (h.disjoint _ u _ w _ x y e)
  induction t, a using Nat.le_induction with
  | base => rfl
  | succ t ht ih =>
    exact (ih (by omega)).trans (B.rank_order f (h.edge i u t ht b) (h.edge j w t ht b)
      ((h.row i u _ ht (by omega)).trans (h.row j w _ ht (by omega)).symm)
      ((h.row i u _ (by omega) b).trans (h.row j w _ (by omega) b).symm)
      (diff _ ht (by omega)) (diff _ (by omega) b))

theorem rank_lt {i : ι} (u : i ∈ I) {t : ℕ} (a : lo ≤ t) (b : t ≤ hi) :
    B.loc (v i t) < s.width t := by
  have e := B.loc_bound (v i t)
  rwa [h.row _ u _ a b] at e

theorem extremes (nonempty : I.Nonempty) :
    ∃ i ∈ I, ∃ j ∈ I, ∀ t, lo ≤ t → t ≤ hi →
      (∀ k ∈ I, B.loc (v i t) ≤ B.loc (v k t) ∧ B.loc (v k t) ≤ B.loc (v j t)) ∧
      B.loc (v i t) + I.card ≤ s.width t ∧ I.card ≤ B.loc (v j t) + 1 := by
  obtain ⟨i,u,left⟩ := I.exists_min_image (fun k => B.loc (v k lo)) nonempty
  obtain ⟨j,w,right⟩ := I.exists_max_image (fun k => B.loc (v k lo)) nonempty
  refine ⟨i,u,j,w,fun t a b => ?_⟩
  have range (k) (hk : k ∈ I) :
      B.loc (v i t) ≤ B.loc (v k t) ∧ B.loc (v k t) ≤ B.loc (v j t) :=
    ⟨le_of_not_gt fun g => not_lt_of_ge (left k hk) ((h.order hk u t a b).mpr g),
     le_of_not_gt fun g => not_lt_of_ge (right k hk) ((h.order w hk t a b).mpr g)⟩
  have sub : I.image (fun k => B.loc (v k t)) ⊆ Finset.Icc (B.loc (v i t)) (B.loc (v j t)) := by
    intro x hx
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_Icc.mpr (range k hk)
  have e := Finset.card_le_card sub
  rw [Finset.card_image_of_injOn (h.rank_inj a b),Nat.card_Icc] at e
  have := h.rank_lt w a b
  have := range j w
  exact ⟨range,by omega⟩

end Aligned

noncomputable def post (i : B.Entry f) := (B.pick f i).site

theorem aligned : B.Aligned f (B.good f) (B.post f) 0 20 where
  row i u t _ ht := (B.pick f i).site_row ((B.good_iff f i).mp u) t ht
  edge i _ t _ ht := (B.pick f i).site_step t ht
  disjoint i _ j _ t _ ht eq := by
    have a : f.graph.connectedComponentMk (B.post f i t) = i.val := (B.pick f i).site_comp t ht
    rw [eq] at a
    exact Subtype.ext (a.symm.trans ((B.pick f j).site_comp t ht))

end SquareHP.Rails.Size.Program
