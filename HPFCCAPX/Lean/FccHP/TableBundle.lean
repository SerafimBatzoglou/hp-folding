module

public import FccHP.TablePins

/-! Sum a uniform per-edge lower bound, even for loops and repeated edges. -/
@[expose] public section
namespace FccHP.Table
open Expander
variable {V I A : Type}

def rejected [Fintype I] (q : I → Query V) (r : V → Bit) :=
  Finset.univ.filter fun i => (q i).check (r ∘ (q i).atBit) ≠ true

theorem count_product {J : Type} [Fintype I] [Fintype J] (s : I → Prop) [DecidablePred s]
    (t : I × J → Prop) [DecidablePred t] (k l : ℕ)
    (h : ∀ i, s i → k ≤ l * (Finset.univ.filter fun j => t (i,j)).card) :
    (Finset.univ.filter s).card * k ≤ l * (Finset.univ.filter t).card := by
  rw [Finset.card_filter,Finset.card_filter,Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases e : s i
  · rw [ite_eq_left e,one_mul,← Finset.card_filter]
    exact h i e
  rw [ite_eq_right e,zero_mul]
  exact Nat.zero_le _

namespace Network
variable (G : Network V I A) (p : Pins V A) (r : Slot V I A → Bit)

def issue (k : Check I A) : Query (Slot V I A) :=
  let q := (G.loc k.1).query (G.test k.1) k.2
  ⟨raw p ∘ q.atBit, fun b => q.check (fun j => convert p (q.atBit j) (b j))⟩

def failed (k : Check I A) :=
  (G.issue p k).check (r ∘ (G.issue p k).atBit) ≠ true

instance (k : Check I A) : Decidable (G.failed p r k) := by unfold failed; infer_instance

variable [Fintype A] [DecidableEq A]

theorem slice (i : I) :
    (Finset.univ.filter fun j => G.failed p r (i,j)) =
      (G.loc i).failures (G.test i) (view p r) := rfl

theorem issue_cost [Fintype I] (d : A) :
    (G.bad (labels p d r)).card * Fintype.card (Schedule A A) ≤
      768 * (rejected (G.issue p) r).card := by
  apply count_product (fun i => ¬ G.holds (labels p d r) i) (G.failed p r)
  intro i bad
  rw [slice]
  exact (G.loc i).violated _ _ d d bad

theorem issue_complete (a : V → A) (b : V → Bit) (h : agrees p a b)
    (yes : ∀ i, G.holds a i) (k : Check I A) :
    (G.issue p k).check (G.lift p a b ∘ (G.issue p k).atBit) = true := by
  obtain ⟨i,j⟩ := k
  by_contra no
  have m : j ∈ Finset.univ.filter (fun u => G.failed p (G.lift p a b) (i,u)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,no⟩
  rw [slice,view_lift G p a b h,
    (G.loc i).satisfied _ _ (a (G.left i)) (a (G.right i)) rfl rfl rfl (yes i)] at m
  exact Finset.notMem_empty _ m

end Network

end FccHP.Table
