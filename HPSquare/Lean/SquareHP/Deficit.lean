module

public import SquareHP.Model

/-! Localizing the defect 2h - 2s for arbitrary folds of capped words. -/
@[expose] public section
namespace SquareHP
open Letter

variable {w : Word} {i j : Idx w}

def backbone (i : Idx w) := Finset.univ.filter fun j => Along i j

@[simp] theorem mem_backbone : j ∈ backbone i ↔ Along i j := by simp [backbone]

theorem backbone_two (cap : Capped w) (hi : i ∈ hs w) : (backbone i).card = 2 := by
  obtain ⟨l,r⟩ := cap i hi
  let a : Idx w := ⟨i.val-1,by omega⟩
  let b : Idx w := ⟨i.val+1,r⟩
  have diff : a ≠ b := by simp [a,b]
  have eq : backbone i = {a,b} := by
    ext j
    simp only [mem_backbone, Along, Finset.mem_insert, Finset.mem_singleton,
      Fin.ext_iff, a, b]
    omega
  rw [eq, Finset.card_pair diff]

namespace Fold
variable (f : Fold w)

def localSites (i : Idx w) := (backbone i ∪ f.mates i).image f.pos

theorem local_subset (i : Idx w) : f.localSites i ⊆ star (f.pos i) := by
  intro y hy
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
  apply mem_star.mpr
  rcases Finset.mem_union.mp hj with a|a
  · exact f.adj_of_along (mem_backbone.mp a)
  · exact ((f.mem_mates).mp a).2.2

theorem card_local (cap : Capped w) (hi : i ∈ hs w) :
    (f.localSites i).card = 2 + (f.mates i).card := by
  have dis : Disjoint (backbone i) (f.mates i) := by
    apply Finset.disjoint_left.mpr
    intro j b m
    exact (f.mem_mates.mp m).2.1 (mem_backbone.mp b)
  rw [localSites, Finset.card_image_of_injective _ f.unique,
    Finset.card_union_of_disjoint dis, backbone_two cap hi]

theorem degree_le (cap : Capped w) (hi : i ∈ hs w) : (f.mates i).card ≤ 2 := by
  have bound := Finset.card_le_card (f.local_subset i)
  rw [f.card_local cap hi, card_star] at bound
  omega

def deficit := 2*(hs w).card - 2*f.score

def deficient := (hs w).filter fun i => (f.mates i).card < 2

theorem degree_budget (cap : Capped w) : f.deficit + 2*f.score = 2*(hs w).card := by
  have bound := Finset.sum_le_sum fun i (hi : i ∈ hs w) => f.degree_le cap hi
  rw [f.sum_mates, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_comm (hs w).card] at bound
  exact Nat.sub_add_cancel bound

theorem score_le (cap : Capped w) : f.score ≤ (hs w).card := by
  have h := f.degree_budget cap
  omega

theorem sum_deficits (cap : Capped w) :
    ∑ i ∈ hs w, (2-(f.mates i).card) = f.deficit := by
  rw [Finset.sum_tsub_distrib _ (fun _ h => f.degree_le cap h), f.sum_mates,
    Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_comm, deficit]

theorem deficient_bound (cap : Capped w) : f.deficient.card ≤ f.deficit := by
  have one : f.deficient.card = ∑ _ ∈ f.deficient, (1 : ℕ) := by simp
  rw [one, deficient, Finset.sum_filter, ← f.sum_deficits cap]
  apply Finset.sum_le_sum
  intro i _
  split <;> omega

def Occupied (x : Site) := ∃ i ∈ hs w, f.pos i = x

def Saturated (x : Site) :=
  ∃ i ∈ hs w, f.pos i = x ∧ (f.mates i).card = 2

theorem sat_of_clean (cap : Capped w) (hi : i ∈ hs w) (h : i ∉ f.deficient) :
    f.Saturated (f.pos i) := by
  have n : ¬ (f.mates i).card < 2 := fun lt => h (Finset.mem_filter.mpr ⟨hi,lt⟩)
  exact ⟨i,hi,rfl,le_antisymm (f.degree_le cap hi) (Nat.le_of_not_lt n)⟩

theorem full_star (cap : Capped w) (hi : i ∈ hs w) (d : (f.mates i).card = 2) :
    f.localSites i = star (f.pos i) := by
  apply Finset.eq_of_subset_of_card_le (f.local_subset i)
  rw [card_star, f.card_local cap hi, d]

theorem private_neighbor (cap : Capped w) (hi : i ∈ hs w)
    (d : (f.mates i).card = 2) {y : Site}
    (a : Adj (f.pos i) y) (empty : ¬ f.Occupied y) :
    ∃ p, w.get p = P ∧ Along i p ∧ f.pos p = y := by
  have hit := mem_star.mpr a
  rw [← f.full_star cap hi d] at hit
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hit
  have out : p ∉ hs w := fun h => empty ⟨p,h,rfl⟩
  have pol : w.get p = P := by
    rw [mem_hs] at out
    cases h : w.get p with
    | H => exact False.elim (out h)
    | P => rfl
  refine ⟨p,pol,?_,rfl⟩
  rcases Finset.mem_union.mp hp with b|m
  · exact mem_backbone.mp b
  · exact False.elim (out (f.mem_mates.mp m).1)

/-- Any shared neighbor of two distinct saturated H sites is itself H. -/
theorem fill (cap : Capped w) (priv : PrivateP w) {x y z : Site}
    (hx : f.Saturated x) (hy : f.Saturated y) (ne : x ≠ y)
    (ax : Adj x z) (ay : Adj y z) : f.Occupied z := by
  by_contra hole
  obtain ⟨i,hi,rfl,di⟩ := hx
  obtain ⟨j,hj,rfl,dj⟩ := hy
  obtain ⟨p,hp,ip,rfl⟩ := f.private_neighbor cap hi di ax hole
  obtain ⟨q,_,jq,eq⟩ := f.private_neighbor cap hj dj ay hole
  obtain rfl := f.unique eq
  exact ne (congrArg f.pos (priv _ hp i hi j hj ip jq))

end Fold
end SquareHP
