module

public import SquareFold.PriorLimits

/-! Retain membership of both units in the specific readings
that supplied them. Insertions use only the discarded partner tip. -/
@[expose] public section
namespace SquareFold.Prior
open SquareHP Alignment Alignment.Match SquareFold.Units

variable {w : Word} {A B : Finset (Idx w)} {d : Disjoint A B} {h : units B < units A}
  {u : Bool} {k : ℕ} {m : Offer}

structure Source (A B : Finset (Idx w)) (m : Offer) : Prop where
  center : m.center ∈ tips (X (!m.centerLeft) A)
  partner : m.tip ∈ tips (X m.centerLeft B)
  shape : if m.insertion then m.singleton = true else m.singleton = single (X m.centerLeft B) m.tip

theorem Source.head (a : Source A B m) : front m ∈ X m.centerLeft B := by
  have p := (Finset.mem_sdiff.mp a.partner).1
  by_cases b : m.singleton = true
  · simpa only [front,width,b,↓reduceIte,sub_zero] using p
  have t := a.shape
  split at t
  · contradiction
  have i : m.tip-2 ∈ pairs (X m.centerLeft B) := by
    by_contra z
    exact b (t.trans (decide_eq_true z))
  rw [front,width,ite_eq_right b]
  exact SquareFold.Units.start i

theorem cell_y {rev : Bool} {x y : ℤ} {r : ℕ}
    (i : Cell.marked x y r ∈ (reading d h rev).cells) : y ∈ tips (X rev B) :=
  cell_tip (d := chosen_disjoint d rev) (h := chosen_more h rev) (rev := rev) i

theorem prior_y {rev : Bool} {x : ℤ} {p : Ending ℤ}
    (i : Cell.plain x (some p) ∈ (reading d h rev).cells) (b : p.run.flag) :
    p.tip ∈ tips (X rev B) :=
  (prior_flag (d := chosen_disjoint d rev) (h := chosen_more h rev) (rev := rev) i b).1

theorem insert_source {x y : ℤ} {a b : Option (Ending ℤ)}
    (i : Cell.plain x a ∈ (reading d h false).cells)
    (j : Cell.plain y b ∈ (reading d h true).cells)
    (e : insertEnd u x y a b = some m) : Source A B m := by
  cases a <;> cases b <;> simp only [insertEnd,reduceCtorEq] at e
  split at e
  · split at e
    · cases e
      exact ⟨cell_x j,prior_y i (by assumption),rfl⟩
    contradiction
  split at e
  · cases e
    exact ⟨cell_x i,prior_y j (by assumption),rfl⟩
  contradiction

theorem emit_source {x y : CellZ} (i : x ∈ (reading d h false).cells)
    (j : y ∈ (reading d h true).cells)
    (e : emit (reading d h false).single (reading d h true).single u x y = some m) :
    Source A B m := by
  cases x with
  | plain x a =>
    cases y with
    | plain y b => exact insert_source i j e
    | marked y t r =>
      rw [emit] at e
      cases e
      exact ⟨cell_x i,cell_y j,rfl⟩
  | marked x t r =>
    cases y with
    | plain y b =>
      rw [emit] at e
      cases e
      exact ⟨cell_x j,cell_y i,rfl⟩
    | marked y z s =>
      rw [emit] at e
      split at e
      · cases e
        exact ⟨cell_x i,cell_y j,rfl⟩
      cases e
      exact ⟨cell_x j,cell_y i,rfl⟩

theorem plan_source (i : m ∈ plan d h u k) : Source A B m := by
  obtain ⟨⟨x,y⟩,p,q⟩ := List.mem_filterMap.mp i
  obtain ⟨a,b⟩ := List.of_mem_zip p
  exact emit_source a (List.mem_rotate.mp b) q

theorem plan_physical (i : m ∈ plan d h u k) : Physical A B (rule d h) m := by
  have a := plan_source i
  exact ⟨(Finset.mem_sdiff.mp a.center).1,fun e => (allowed d h m e).2,
    (Finset.mem_sdiff.mp a.partner).1,a.head,
    offers_start (A := reading d h false) (B := reading d h true) (u := u) (k := k) i,
    rule_limit a.shape⟩

theorem per_shift (s : Sides A B)
    (a : onCircle (Follows (Sites.period w) (rule d h)) (plan d h u k))
    (l : oneTurn left (plan d h u k)) (r : oneTurn right (plan d h u k)) :
    ∃ f : Fold w, tally (plan d h u k) (net (rule d h)) ≤ 2*(2*(paid f (A ∪ B):ℤ)+1) :=
  physical_circle s (fun _ i => plan_physical i) a l r

end SquareFold.Prior
