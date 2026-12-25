module

public import SquareFold.ThinFold

/-! Apply the separate bounds to all three pairs of occupied labels.
This argument counts the lost centers only once. -/
@[expose] public section
namespace SquareFold.Swing
open SquareHP SquareFold.Units
variable {w : Word} {A B : Finset (Idx w)} {rev : Bool} {z z' : ℤ}

theorem three_thin {i j k : ℕ} (x : Thin i j) (y : Thin i k) (z : Thin j k) :
    i+j+k ≤ 21 := by
  unfold Thin at *
  omega

def Triple (rev : Bool) (A B : Finset (Idx w)) (z : ℤ) :=
  z < 26 → 17 ≤ (mids rev B).card → (lengthsX rev A B).length = 3 →
    (free rev A B).card ≤ 21

theorem Triple.raise (h : Triple rev A B z) (le : z ≤ z') : Triple rev A B z' :=
  fun low => h (le.trans_lt low)

theorem triple (w : Word) (c : ℕ) (rev : Bool) :
    ∃ f : Fold w, Triple rev (arms w c).1 (arms w c).2 (score c f) := by
  let A := (arms w c).1
  let B := (arms w c).2
  let M := armB rev B
  let K := M.filter fun x => 0 < outX rev A B x
  by_cases count : (lengthsX rev A B).length = 3
  case neg => exact ⟨line w,fun _ _ e => (count e).elim⟩
  change (bins M (outX rev A B)).length = 3 at count
  rw [bins,List.length_map,Finset.length_sort] at count
  obtain ⟨u,v,t,uv,ut,vt,e⟩ := Finset.card_eq_three.mp (show K.card = 3 from count)
  have sub : ({u,v,t} : Finset ℤ) ⊆ M := e ▸ (show K ⊆ M from Finset.filter_subset _ _)
  have i : u ∈ M := sub (by simp)
  have j : v ∈ M := sub (by simp)
  have k : t ∈ M := sub (by simp)
  let N := fun u => (oneBin rev A B u).card
  have pair {x y : ℤ} (l : x ∈ M) (r : y ∈ M) (ne : x ≠ y) :
      ∃ f : Fold w, score c f < 26 → 17 ≤ (mids rev B).card → Thin (N x) (N y) := by
    rcases lt_or_gt_of_ne ne with a|a
    · simpa only [sub_add_cancel] using thin_fold w c rev (x-1) (y-1) (by omega)
        (by rw [sub_add_cancel]; exact l) (by rw [sub_add_cancel]; exact r)
    obtain ⟨f,b⟩ := thin_fold w c rev (y-1) (x-1) (by omega)
      (by rw [sub_add_cancel]; exact r) (by rw [sub_add_cancel]; exact l)
    rw [sub_add_cancel,sub_add_cancel] at b
    exact ⟨f,fun lo many => (b lo many).rev⟩
  obtain ⟨f₁,a⟩ := pair i j uv
  obtain ⟨f₂,b⟩ := pair i k ut
  obtain ⟨f₃,g⟩ := pair j k vt
  refine ⟨selectFold c f₁ (selectFold c f₂ f₃),?_⟩
  change Triple rev A B _
  intro low many _
  rw [select_score,select_score] at low
  have sum := three_thin (a (by omega) many) (b (by omega) many) (g (by omega) many)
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
  exact (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans
    ((Nat.add_le_add_right (Finset.card_union_le _ _) _).trans sum))

def TriplePrices (A B : Finset (Idx w)) (z : ℤ) := ∀ rev, Triple rev A B z

theorem triple_witness (w : Word) (c : ℕ) :
    ∃ f : Fold w, TriplePrices (arms w c).1 (arms w c).2 (score c f) := by
  obtain ⟨f,a⟩ := triple w c false
  obtain ⟨g,b⟩ := triple w c true
  refine ⟨selectFold c f g,fun rev => ?_⟩
  rw [select_score]
  cases rev
  · exact a.raise (le_max_left _ _)
  exact b.raise (le_max_right _ _)

end SquareFold.Swing
