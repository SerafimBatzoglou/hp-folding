module

public import SquareFold.ArcDistances

/-! The same midpoint prefixes give the three distances. The third
pair spans the complement of the first two intervals. -/
@[expose] public section
namespace SquareFold.Swing.Arcs
open SquareHP SquareFold.Units
variable {H : ℕ} {w : Word} {A B D : Finset (Idx w)} {rev : Bool} {u v t : ℤ} {m : ℕ}

theorem ordered_three (s : Alignment.Sides A B) (d : Disjoint A B)
    (l : A ⊆ D) (r : B ⊆ D) (z : Limited (Sites.board rev D) H)
    (size : H < m ∧ 4*H ≤ 3*m ∧ 2*m ≤ 3*H) (many : m ≤ (mids rev B).card)
    (i : u ∈ armB rev B) (j : v ∈ armB rev B) (k : t ∈ armB rev B)
    (uv : u < v) (vt : v < t) :
    (oneBin rev A B u).card + (oneBin rev A B v).card + (oneBin rev A B t).card + m ≤ 3*H := by
  let V := mids rev B
  let a := count V (v-1) - count V (u-1)
  let b := count V (t-1) - count V (v-1)
  let c := V.card - (count V (t-1) - count V (u-1))
  have ab := count_le V (show u-1 ≤ v-1 by omega)
  have bc := count_le V (show v-1 ≤ t-1 by omega)
  have top : count V (t-1) ≤ V.card := Finset.card_le_card (Finset.filter_subset _ _)
  have eq : a+b+c = V.card := by unfold a b c; omega
  have diff : count V (t-1) - count V (u-1) = a+b := by unfold a b; omega
  have p := distance_pair s d l r z uv i j
  have q := distance_pair s d l r z vt j k
  have h := distance_pair s d l r z (uv.trans vt) i k
  change TestPair H _ _ a (V.card-a) at p
  change TestPair H _ _ b (V.card-b) at q
  change TestPair H _ _ (count V (t-1) - count V (u-1)) c at h
  rw [show V.card-a = b+c by omega] at p
  rw [show V.card-b = c+a by omega] at q
  rw [diff] at h
  exact p.triangle q h.flip.other size (eq.symm ▸ many)

theorem three_free (s : Alignment.Sides A B) (d : Disjoint A B)
    (l : A ⊆ D) (r : B ⊆ D) (z : Limited (Sites.board rev D) H)
    (size : H < m ∧ 4*H ≤ 3*m ∧ 2*m ≤ 3*H) (many : m ≤ (mids rev B).card)
    (count : (lengthsX rev A B).length = 3) :
    (free rev A B).card + m ≤ 3*H := by
  let M := armB rev B
  let K := M.filter fun x => 0 < outX rev A B x
  change (bins M (outX rev A B)).length = 3 at count
  rw [bins,List.length_map,Finset.length_sort] at count
  obtain ⟨u,v,t,uv,ut,vt,e⟩ := Finset.card_eq_three.mp (show K.card = 3 from count)
  have sub : ({u,v,t} : Finset ℤ) ⊆ M := e ▸ (show K ⊆ M from Finset.filter_subset _ _)
  have i : u ∈ M := sub (by simp)
  have j : v ∈ M := sub (by simp)
  have k : t ∈ M := sub (by simp)
  let N := fun u => (oneBin rev A B u).card
  have sum : N u + N v + N t + m ≤ 3*H := by
    unfold N
    rcases lt_or_gt_of_ne uv with a|a
    · rcases lt_or_gt_of_ne vt with b|b
      · exact ordered_three s d l r z size many i j k a b
      rcases lt_or_gt_of_ne ut with c|c
      · have := ordered_three s d l r z size many i k j c b
        omega
      have := ordered_three s d l r z size many k i j c a
      omega
    rcases lt_or_gt_of_ne ut with b|b
    · have := ordered_three s d l r z size many j i k a b
      omega
    rcases lt_or_gt_of_ne vt with c|c
    · have := ordered_three s d l r z size many j k i c b
      omega
    have := ordered_three s d l r z size many k j i c a
    omega
  let U := oneBin rev A B u
  let V := oneBin rev A B v
  let T := oneBin rev A B t
  have cover : free rev A B ⊆ U ∪ V ∪ T := by
    intro x m
    obtain ⟨p,h,rfl⟩ := Finset.mem_image.mp m
    obtain ⟨cen,iso⟩ := Finset.mem_inter.mp h
    have own : ownerX rev B p ∈ M := by
      rw [show M = reflect (-1) (heads (Y rev B)) from rfl,reflected,ownerX,sub_sub_cancel]
      exact predecessor_mem ⟨_,reflected.mp i⟩ _
    have ok : ownerX rev B p ∈ K := Finset.mem_filter.mpr
      ⟨own,Finset.card_pos.mpr ⟨p,Finset.mem_filter.mpr ⟨iso,rfl⟩⟩⟩
    rw [e,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at ok
    rw [Finset.mem_union,Finset.mem_union]
    have has (y : ℤ) (eq : ownerX rev B p = y) : coord rev p ∈ oneBin rev A B y :=
      Finset.mem_image_of_mem _ (Finset.mem_inter.mpr ⟨cen,Finset.mem_filter.mpr ⟨iso,eq⟩⟩)
    rcases ok with q|q|q
    · exact Or.inl (Or.inl (has u q))
    · exact Or.inl (Or.inr (has v q))
    exact Or.inr (has t q)
  have := Finset.card_le_card cover
  have := Finset.card_union_le (U ∪ V) T
  have := Finset.card_union_le U V
  change U.card + V.card + T.card + m ≤ 3*H at sum
  omega

end SquareFold.Swing.Arcs
