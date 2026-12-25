module

public import CubicHP.RunCode

/-! Each group is sorted in linear order and then read from the
correct end. No two successive switches skip a full run pair. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Run
noncomputable section
open Finset

def sorted (s : Finset ℕ) := s.sort (· ≤ ·)

def order {α : Type} (rev : Bool) (ks : List α) := if rev then ks.reverse else ks

def direction (w : Word) (r : ℕ) : Bool :=
  decide (∃ i ∈ group w r, left w ≤ origin w i)

def visit (w : Word) (r : ℕ) := order (direction w r) (sorted (group w r))

variable {w : Word} {s : Finset ℕ} {i j r : ℕ}

theorem asc (s : Finset ℕ) : (sorted s).Pairwise (· < ·) :=
  List.sortedLT_iff_pairwise.mp s.sortedLT_sort

@[simp] theorem mem_sorted : i ∈ sorted s ↔ i ∈ s := mem_sort _

@[simp] theorem mem_visit : i ∈ visit w r ↔ i ∈ group w r := by
  unfold visit order
  split <;> simp

theorem visit_perm (w : Word) (r : ℕ) : (visit w r).Perm (group w r).toList := by
  have a : (sorted (group w r)).Perm (group w r).toList := sort_perm_toList _ _
  unfold visit order
  split
  · exact (List.reverse_perm _).trans a
  exact a

theorem along (a : i ∈ group w r) : aligned w (direction w r) i := by
  simp only [aligned,direction,decide_eq_true_eq]
  split
  · rename_i h
    obtain ⟨j,b,l⟩ := h
    exact le_of_not_gt fun t => l.not_gt ((same_side a b).1.mp t)
  rename_i h
  exact lt_of_not_ge fun l => h ⟨i,a,l⟩

theorem ordered_pairs (conv : ∀ i ∈ s, ∀ j ∈ s, ∀ t ∈ linear w, i < t → t < j → t ∈ s) :
    (sorted s).IsChain (Adjacent w) := by
  rw [List.isChain_iff_forall_rel_of_append_cons_cons]
  intro i j l u eq
  have a := asc s
  rw [eq,List.pairwise_append] at a
  obtain ⟨_,b,c⟩ := a
  obtain ⟨d,e⟩ := List.pairwise_cons.mp b
  have ij := d j (by simp)
  refine ⟨ij,?_⟩
  intro t h x y
  have it : i ∈ s := mem_sorted.mp (by rw [eq]; simp)
  have jt : j ∈ s := mem_sorted.mp (by rw [eq]; simp)
  have k := mem_sorted.mpr (conv i it j jt t h x y)
  rw [eq,List.mem_append,List.mem_cons,List.mem_cons] at k
  rcases k with m|m|m|m
  · exact (c t m i (by simp)).not_ge x.le
  · omega
  · omega
  exact y.not_ge ((List.pairwise_cons.mp e).1 t m).le

theorem visit_chain (w : Word) (r : ℕ) :
    (visit w r).IsChain (link w (direction w r)) := by
  have h : (sorted (group w r)).IsChain (Adjacent w) :=
    ordered_pairs fun _ a _ b _ c => consecutive a b c
  unfold visit
  cases direction w r
  · exact h
  exact List.isChain_reverse.mpr h

theorem inner_chain (w : Word) : (sorted (interior w)).IsChain (Adjacent w) := by
  apply ordered_pairs
  intro i a j b t c x y
  exact mem_filter.mpr ⟨c,⟨i,(mem_filter.mp a).1,x⟩,j,(mem_filter.mp b).1,y⟩

theorem earlier {a b : ℕ} (l : a < b) (u : i ∈ sorted (group w a))
    (v : j ∈ sorted (group w b)) : i < j := by
  have := (mem_filter.mp (mem_sorted.mp u)).2
  have := (mem_filter.mp (mem_sorted.mp v)).2
  by_contra! e
  have := zone_mono w e
  omega

theorem join (w : Word) :
    sorted (interior w) =
      sorted (group w 0) ++ (sorted (group w 1) ++ sorted (group w 2)) := by
  have a := asc (interior w)
  have b : (sorted (group w 0) ++ (sorted (group w 1) ++
      sorted (group w 2))).Pairwise (· < ·) := by
    rw [List.pairwise_append,List.pairwise_append]
    refine ⟨asc _,⟨asc _,asc _,fun _ u _ v => earlier (by decide) u v⟩,?_⟩
    intro i u j v
    rcases List.mem_append.mp v with t|t <;> exact earlier (by decide) u t
  apply List.Perm.eq_of_pairwise (fun _ _ _ _ x y => by omega) a b
  rw [List.perm_ext_iff_of_nodup a.nodup b.nodup]
  intro k
  have := zone_le w k
  simp only [List.mem_append,mem_sorted,group,mem_filter]
  grind

end
end CubicHP.Ratio.Frontier.Run
