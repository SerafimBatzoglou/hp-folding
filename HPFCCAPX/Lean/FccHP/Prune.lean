module

public import FccHP.Thin

/-! Delete every proposal that shares an AB or BC occurrence with
another. AC occurrences are the indices themselves. -/
@[expose] public section
namespace FccHP.Thin
variable {α β : Type} [Fintype α] [DecidableEq α] [DecidableEq β]
  {x y : α} {B : Finset α} {f : α → Option β}

def left (c : α → Option (β × β)) (x : α) := (c x).map Prod.fst
def right (c : α → Option (β × β)) (x : α) := (c x).map Prod.snd

def prune (c : α → Option (β × β)) (x : α) : Option (β × β) :=
  if unique (left c) x && unique (right c) x then c x else none

variable {c : α → Option (β × β)} {l r l' r' : β}

theorem kept (h : prune c x = some (l,r)) :
    c x = some (l,r) ∧ unique (left c) x ∧ unique (right c) x := by
  unfold prune at h
  split at h
  · exact ⟨h,Bool.and_eq_true_iff.mp (by assumption)⟩
  contradiction

theorem disjoint (h : prune c x = some (l,r)) (g : prune c y = some (l',r')) (ne : x ≠ y) :
    l ≠ l' ∧ r ≠ r' := by
  obtain ⟨a,ab,bc⟩ := kept h
  have b := (kept g).1
  constructor
  · intro e
    exact ne (unique_iff.mp ab y (by simp [left,a,b,e]))
  · intro e
    exact ne (unique_iff.mp bc y (by simp [right,a,b,e]))

theorem loss (present : ∀ i, i ∉ B → ∃ l r, c i = some (l,r))
    (sep : ∀ i j, i ∉ B → j ∉ B → i ≠ j → ∀ l r l' r',
      c i = some (l,r) → c j = some (l',r') → l ≠ l' ∧ r ≠ r') :
    ∃ bad : Finset α, bad.card ≤ 3*B.card ∧
      ∀ i, i ∉ bad → ∃ l r, prune c i = some (l,r) := by
  have both (i j : α) (m : i ∉ B) (n : j ∉ B) (ne : i ≠ j) :
      left c i ≠ left c j ∧ right c i ≠ right c j := by
    obtain ⟨l,r,a⟩ := present i m
    obtain ⟨u,v,b⟩ := present j n
    simpa [left,right,a,b] using sep i j m n ne _ _ _ _ a b
  have l := spoiled_le (f := left c) (B := B)
    (fun i j m n eq => Classical.byContradiction (fun ne => (both i j m n ne).1 eq))
  have r := spoiled_le (f := right c) (B := B)
    (fun i j m n eq => Classical.byContradiction (fun ne => (both i j m n ne).2 eq))
  refine ⟨B ∪ (spoiled (left c) B ∪ spoiled (right c) B),?_,?_⟩
  · exact (Finset.card_union_le _ _).trans ((Nat.add_le_add_left
      ((Finset.card_union_le _ _).trans (Nat.add_le_add l r)) _).trans (by omega))
  intro i out
  simp only [Finset.mem_union,not_or] at out
  obtain ⟨a,b,eq⟩ := present i out.1
  have ok (f : α → Option β) (m : i ∉ spoiled f B) : unique f i = true := by
    cases e : unique f i with
    | false => exact (m (Finset.mem_filter.mpr ⟨Finset.mem_univ _,out.1,e⟩)).elim
    | true => rfl
  exact ⟨a,b,by simp [prune,ok _ out.2.1,ok _ out.2.2,eq]⟩

end FccHP.Thin
