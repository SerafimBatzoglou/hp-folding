module

public import SquareFold.TokenTips

/-! Merge the two physical inventories in order of last site.
The two projections recover the original inventories exactly. -/
@[expose] public section
namespace SquareFold.Alignment

def tagged (X : Finset ℤ) (i : ℤ) : ℤ ⊕ ℤ :=
  if i ∈ X then .inl i else .inr i

def ordered (X Y : Finset ℤ) := ((X ∪ Y).sort (· ≤ ·)).map (tagged X)

def site : ℤ ⊕ ℤ → ℤ
  | .inl x => x
  | .inr y => y

variable {X Y : Finset ℤ}

theorem last_order (X Y : Finset ℤ) :
    (ordered X Y).map site = (X ∪ Y).sort (· ≤ ·) := by
  have e : site ∘ tagged X = id := by
    funext i
    simp only [Function.comp_apply,tagged,id]
    split <;> rfl
  rw [ordered,List.map_map,e,List.map_id]

theorem projections (X : Finset ℤ) (L : List ℤ) :
    xs (L.map (tagged X)) = L.filter (fun i => decide (i ∈ X)) ∧
    ys (L.map (tagged X)) = L.filter (fun i => decide (i ∉ X)) := by
  induction L with
  | nil => exact ⟨rfl,rfl⟩
  | cons i L ih =>
    rw [List.map_cons,tagged,List.filter_cons,List.filter_cons]
    by_cases e : i ∈ X
    · rw [ite_eq_left e,decide_eq_true e,decide_eq_false (not_not.mpr e)]
      exact ⟨congrArg (i :: ·) ih.1,ih.2⟩
    rw [ite_eq_right e,decide_eq_false e,decide_eq_true e]
    exact ⟨ih.1,congrArg (i :: ·) ih.2⟩

theorem inventories (d : Disjoint X Y) :
    (xs (ordered X Y)).Nodup ∧ (xs (ordered X Y)).toFinset = X ∧
    (ys (ordered X Y)).Nodup ∧ (ys (ordered X Y)).toFinset = Y := by
  obtain ⟨l,r⟩ := projections X ((X ∪ Y).sort (· ≤ ·))
  have ok := Finset.sort_nodup (X ∪ Y) (· ≤ ·)
  rw [ordered,l,r,List.toFinset_filter,List.toFinset_filter,Finset.sort_toFinset]
  refine ⟨ok.filter _,?_,ok.filter _,?_⟩
  · ext z
    simp
  ext z
  simp only [Finset.mem_filter,Finset.mem_union,decide_eq_true_eq]
  exact ⟨fun h => h.1.resolve_left h.2,fun j => ⟨Or.inr j,fun i => Finset.disjoint_left.mp d i j⟩⟩

theorem sizes_eq (d : Disjoint X Y) :
    (xs (ordered X Y)).length=X.card ∧ (ys (ordered X Y)).length=Y.card := by
  obtain ⟨i,l,j,r⟩ := inventories d
  exact ⟨(List.toFinset_card_of_nodup i).symm.trans (congrArg Finset.card l),
    (List.toFinset_card_of_nodup j).symm.trans (congrArg Finset.card r)⟩

end SquareFold.Alignment
