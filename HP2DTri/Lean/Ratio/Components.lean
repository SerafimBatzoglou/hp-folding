module
public import Ratio.Lines
public import Ratio.Peel
public import Ratio.Ports
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Sum the geometric bounds across arbitrary H components. -/
@[expose] public section
namespace Ratio
open Finset

def allowance (t : ℕ) : ℤ := min 3 (2 * (t : ℤ) - lineCost t)

def priceSum (ts : List ℕ) := (ts.map lineCost).sum
def allowanceSum (ts : List ℕ) := (ts.map allowance).sum

namespace Assigned
variable {X Y : Finset Site} {p : Ports}

theorem subset (h : Assigned X p) (s : Y ⊆ X) : Assigned Y p where
  capacity x hx := h.capacity x (s hx)
  sound x hx y hy :=
    let a := h.sound x (s hx) y hy
    ⟨a.1,fun e => a.2 (s e)⟩

theorem exterior (h : Assigned X p) :
    X.card + (X.biUnion p).card ≤ (halo X).card := by
  have dis : Disjoint X (X.biUnion p) := by
    refine disjoint_left.mpr ?_
    intro y hy m
    obtain ⟨x,hx,mp⟩ := mem_biUnion.mp m
    exact (h.sound x hx y mp).2 hy
  rw [← card_union_of_disjoint dis]
  apply card_le_card
  intro y hy
  rcases mem_union.mp hy with m|m
  · exact subset_halo _ m
  obtain ⟨x,hx,mp⟩ := mem_biUnion.mp m
  exact halo_adj hx (h.sound x hx y mp).1

theorem slots (h : Assigned X p) : (X.biUnion p).card ≤ X.card * 2 := by
  calc
    _ ≤ ∑ x ∈ X, (p x).card := card_biUnion_le
    _ ≤ ∑ _x ∈ X, 2 := Finset.sum_le_sum h.capacity
    _ = _ := by simp

theorem local_cost (h : Assigned X p) (c : Joined X) :
    2 * ((X.biUnion p).card : ℤ) ≤ (boundary X).card + 2 * allowance X.card := by
  have := h.exterior
  have := h.slots
  have := c.halo_bound
  have := degree_count X
  have := cost_lower X c.ne
  unfold allowance
  omega

theorem split_cost (h : Assigned X p) :
    ∃ ts : List ℕ, ts.sum = X.card ∧ (∀ t ∈ ts, 0 < t) ∧
      2 * priceSum ts ≤ (boundary X).card ∧
      2 * ((X.biUnion p).card : ℤ) ≤ (boundary X).card + 2 * allowanceSum ts := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    by_cases ne : X.Nonempty
    · by_cases c : Joined X
      · refine ⟨[X.card],by simp, by simpa using card_pos.mpr ne,?_,?_⟩
        · simpa [priceSum] using cost_lower X ne
        · simpa [allowanceSum] using h.local_cost c
      obtain ⟨Y,s,ny,neq,cl⟩ := separate ne c
      obtain ⟨ys,sy,py,dy,jy⟩ :=
        ih Y (Finset.ssubset_iff_subset_ne.mpr ⟨s,neq⟩) (h.subset s)
      obtain ⟨zs,sz,pz,dz,jz⟩ := ih _ (sdiff_ssubset s ny) (h.subset sdiff_subset)
      have sizes := card_sdiff_add_card_eq_card s
      have add : (boundary X).card = (boundary Y).card + (boundary (X \ Y)).card := by
        have := inside_card_split s cl
        have := degree_count X
        have := degree_count Y
        have := degree_count (X \ Y)
        omega
      have e : X.biUnion p = Y.biUnion p ∪ (X \ Y).biUnion p := by
        rw [← union_biUnion,union_sdiff_of_subset s]
      refine ⟨ys ++ zs,by rw [List.sum_append]; omega,?_,?_,?_⟩
      · intro t ht
        exact (List.mem_append.mp ht).elim (py t) (pz t)
      · rw [priceSum,List.map_append,List.sum_append,add]
        unfold priceSum at *
        omega
      · have := card_union_le (Y.biUnion p) ((X \ Y).biUnion p)
        rw [e,add,allowanceSum,List.map_append,List.sum_append]
        unfold allowanceSum at *
        omega
    · rw [not_nonempty_iff_eq_empty.mp ne]
      exact ⟨[],by simp [priceSum,allowanceSum]⟩

end Assigned

/-- A certificate that every component partition costs at least b. -/
def Charge (h p b : ℕ) : Prop :=
  ∀ ts : List ℕ, ts.sum = h → (∀ t ∈ ts, 0 < t) →
    b ≤ priceSum ts ∨ (b : ℤ) + allowanceSum ts ≤ p

theorem Fold.component_cap {l r : ℕ} {ns : List ℕ} (f : Fold (spell l ns r))
    (b : ℕ) (charge : Charge (ns.length + 1) (demand (ns.map flag)) b) :
    f.score + zeros (ns.map flag) + b ≤ 3 * (ns.length + 1) := by
  obtain ⟨ts,eq,pos,a,c⟩ := f.assigned.split_cost
  rw [f.card_black,hs_count,spell_count] at eq
  have due := (touched_lower l ns r).trans f.ports_lower
  have e := f.score_identity
  rw [bonds_spell,hs_count,spell_count] at e
  rcases charge ts eq pos with h|h <;> omega

end Ratio
