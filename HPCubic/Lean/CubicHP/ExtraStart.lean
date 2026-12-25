module

public import CubicHP.ExtraCorner

/-! At a late genuine start, spend the virtual level's first pair,
keep every other paired and cross contact and add the spare bend. -/
@[expose] public section
namespace CubicHP.Ratio.Single
open Weave

variable {u v : ℕ → ℕ} {H : ℕ → Prop} {d n e : ℕ}

theorem Spare.rest (s : Spare n u v e) (x : u 0 = 2) (l : 0 < n)
    (p : ∀ i, 0 < i → i ≤ n → H (u i)) (q : ∀ i ≤ n, H (v i)) (h : H e) :
    Wins (bonus n e u v) (v 0) H (2*n+1) := by
  have a (i) (b : i ≤ n) : u i+1 < e := by
    have := s.out.mono b le_rfl
    have := s.beforeBend
    omega
  have b (i) (u : i ≤ n) : e < v i := by
    have := s.reverse u le_rfl
    have := s.afterBend
    omega
  apply insert_extra (i := u n) (e := e)
  · let f := fun i => edge u v (i+1)
    refine ⟨(Finset.range (2*n)).image f,?_,?_⟩
    · rw [Finset.card_image_of_injOn,Finset.card_range]
      intro i hi j hj eq
      have := Finset.mem_range.mp hi
      have := Finset.mem_range.mp hj
      exact Nat.succ.inj (s.edge_unique (by omega) (by omega) eq)
    intro t ht
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
    have k := Finset.mem_range.mp hi
    have r : (i+1+1)/2 ≤ n := by omega
    have m : (i+1)/2 ≤ n := by omega
    refine ⟨s.reverse (Nat.zero_le _) m,s.apart k (fun _ =>
      (a n le_rfl).trans (b n le_rfl)),⟨p _ (by omega) r,(Nat.lt_of_succ_lt (a _ r)).ne⟩,
      ⟨q _ m,(b _ m).ne'⟩,?_⟩
    simp only [f,edge,s.early x r,s.late m]
    exact across (by omega)
  refine ⟨(b 0 (Nat.zero_le _)).le,a n le_rfl,p _ l le_rfl,h,?_⟩
  change Adj (bonus n e u v (u n)) (bonus n e u v e)
  rw [s.early x le_rfl,s.extra x]
  simp [anchor,ray,Adj,dirs,Prod.mk_sub_mk]
  rfl

theorem Batch.extraLate (p : Batch H d n (n+3) u v) (x : 4 ≤ u 0)
    (h : H (u 0)) (z : v (n+3)+3 ≤ d) :
    Template false false false d H (2*n+3) (shallow d (n+1) (spareStart u) v) := by
  have s : Spare (n+1) (spareStart u) (turnBack v (n+3)) (v 1) := by
    have := p.sep
    have := p.spacing (show 0 < 1 by omega) (by omega)
    refine ⟨⟨((p.trim (n+2) (by omega)).spareOrder x).out,
      fun i _ => (p.late (n+3-i) (by omega)).2.1,?_,?_⟩,
      (p.late 1 (by omega)).2.1,?_,?_⟩
    · intro i j a b
      exact p.strict (n+3-j) (n+3-i) (by omega) (by omega)
    · change u n < v (n+3-(n+1))
      rw [show n+3-(n+1) = 2 by omega]
      have := p.spacing (show 1 < 2 by omega) (by omega)
      omega
    · change u n + 3 ≤ v 1
      omega
    rw [turnBack,show n+3-(n+1) = 2 by omega]
    exact p.spacing (by omega) (by omega)
  have real (i : ℕ) (l : 0 < i) (b : i ≤ n+1) : H (spareStart u i) := by
    cases i with
    | zero => omega
    | succ i =>
      change H (u i)
      rcases Nat.eq_zero_or_pos i with rfl|a
      · exact h
      exact p.marks.rest _ a (by omega)
  have w := s.rest rfl (by omega) real
    (fun i _ => (p.late (n+3-i) (by omega)).2.2) (p.late 1 (by omega)).2.2
  have := p.even
  have := (p.late (n+3) le_rfl).2.1
  rw [show 2*n+3 = 2*(n+1)+1 by omega]
  exact (s.raised rfl).paid z (by change (d-v (n+3))%2 = 1; omega) w

end CubicHP.Ratio.Single
