module

public import SquareFold.FinalGrid

/-! At equality, adding either missing end of a represented
double would increase the site count with the same representatives.
Thus all the represented doubles are clear on both sides. -/
@[expose] public section
namespace SquareFold.Mixed
open SquareHP SquareFold.Units Alignment Swing Swing.Arcs
variable {w : Word} {A B : Finset (Idx w)} {rev : Bool} {G U V : Finset ℤ}
    {x : ℕ → ℤ} {u y z : ℤ}

theorem at_equality (h : Tight (Sites.period w) (mids rev B))
    (sub : G ⊆ X rev B)
    (eq : B.card+2*(reps (mids rev B) G).card ≤ G.card+2*(mids rev B).card)
    (i : y ∈ reps (mids rev B) G) (j : y-1 = z ∨ y+1 = z) : z ∈ G := by
  have s : z ∈ X rev B := by
    obtain ⟨l,r,_⟩ := mid_endpoints (reps_sub i)
    rcases j with rfl|rfl
    · exact l
    exact r
  have small : reps (mids rev B) (insert z G) ⊆ reps (mids rev B) G := by
    intro a p
    obtain ⟨t,m⟩ := Finset.mem_filter.mp p
    by_cases e : a = y
    · rwa [e]
    have sep : a+4 ≤ y ∨ y+4 ≤ a := by
      rcases lt_or_gt_of_ne e with l|l
      · exact .inl (h _ t _ (reps_sub i) l).1.1
      exact .inr (h _ (reps_sub i) _ t l).1.1
    simp only [Finset.mem_insert] at m
    apply Finset.mem_filter.mpr
    exact ⟨t,by rcases m with (p|p)|(p|p) <;> first | exact .inl p | exact .inr p | omega⟩
  have b := reps_card h (T := X rev B)
    (fun _ t => ⟨(mid_endpoints t).1,(mid_endpoints t).2.1⟩) (Finset.insert_subset s sub)
  rw [X_card] at b
  have := Finset.card_le_card small
  by_contra ne
  rw [Finset.card_insert_of_notMem ne] at b
  omega

def Wide (x : ℕ → ℤ) (S : Finset ℤ) :=
  ∀ y ∈ S, ∀ i, x i+4 ≤ y ∨ y+4 ≤ x i

theorem wide_lift (s : Sides A B) (d : Disjoint A B) (C : U ⊆ X rev (centers A))
    (p : Listing (Sites.period w) U x) (u : ℤ) (sub : G ⊆ X rev (isolated B A))
    (eq : B.card+2*(reps (mids rev B) G).card ≤ G.card+2*(mids rev B).card) :
    Wide x ((reps (mids rev B) G).image (lift (Sites.period w) u)) := by
  have tight : Tight (Sites.period w) (mids rev B) :=
    fun _ i _ j => tight_tokens s rev _ (Finset.mem_union_left _ i) _ (Finset.mem_union_left _ j)
  intro t h i
  obtain ⟨y,m,rfl⟩ := Finset.mem_image.mp h
  have full : ∀ z, y-1 = z ∨ y+1 = z → z ∈ X rev (isolated B A) :=
    fun _ z => sub (at_equality tight (sub.trans (Finset.image_mono _
      (Finset.filter_subset _ _))) eq m z)
  let a := x (i%U.card)
  have am : a ∈ X rev (centers A) := C (p.mem _ (Nat.mod_lt _ p.pos))
  have left : a ∈ X rev A := Finset.image_mono _ (center_sub A) am
  let P := Sites.period w
  have space : (a-y)%2 = 0 ∧ a+4 ≤ y+P ∧ y+4 ≤ a+P :=
    cross s am (Finset.mem_union_left _ (reps_sub m))
  have := Arc.sep_coord d.symm (full _ (.inl rfl)) left
  have := Arc.sep_coord d.symm (full _ (.inr rfl)) left
  have far : a+4 ≤ y ∨ y+4 ≤ a := by omega
  have hp : 0 < P := (Sites.board rev A).pos
  have apart (j : ℕ) : x i+4 ≤ y+P*(j:ℤ) ∨ y+P*(j:ℤ)+4 ≤ x i := by
    rw [p.lap i]
    change a+P*(↑(i/U.card):ℤ)+4 ≤ _ ∨ _ ≤ a+P*(↑(i/U.card):ℤ)
    have step {r t : ℕ} (l : r < t) : P*(r:ℤ)+P ≤ P*(t:ℤ) := by
      simpa only [Nat.cast_add,Nat.cast_one,mul_add,mul_one] using
        Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (show r+1 ≤ t by omega)) hp.le
    rcases lt_trichotomy (i/U.card) j with e|e|e
    · have := step e
      omega
    · rw [e]; omega
    have := step e
    omega
  have := apart 1
  have := apart 2
  unfold lift roll
  change x i+4 ≤ (if y < u then y+P else y)+P ∨ (if y < u then y+P else y)+P+4 ≤ x i
  split <;> omega

end SquareFold.Mixed
