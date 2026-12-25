module
public import Ratio.Realize

/-! Reading the flag word backwards exchanges the tail lengths.
Reverse the list of occupied sites to recover a walk in chain order. -/
@[expose] public section
namespace Ratio
open Letter

theorem reverse_polar (l : ℕ) (w : Word) :
    (polar l w).reverse = w.reverse ++ polar l [] := by
  induction l with
  | zero => simp [polar]
  | succ l ih =>
    rw [polar,List.reverse_cons,ih,List.append_assoc,polar_append]
    have e : polar l [P] = polar (l+1) [] := by
      clear ih
      induction l with
      | zero => rfl
      | succ k ih => exact congrArg (P :: ·) ih
    rw [List.nil_append,e]

theorem spell_cons (l n r : ℕ) (ns : List ℕ) :
    spell l (n::ns) r = polar l [H] ++ spell n ns r := spell_split _ _ _

theorem spell_snoc (l n r : ℕ) (ns : List ℕ) :
    spell l (ns ++ [n]) r = spell l ns n ++ H :: polar r [] := by
  induction ns generalizing l with
  | nil =>
    rw [List.nil_append,spell_cons,spell_split l [],List.append_assoc]
    simp [spell,after,polar_append]
  | cons a ns ih =>
    rw [List.cons_append,spell_cons,spell_cons l a n,ih,List.append_assoc]

theorem spell_reverse (l : ℕ) (ns : List ℕ) (r : ℕ) :
    (spell l ns r).reverse = spell r ns.reverse l := by
  induction ns generalizing l with
  | nil =>
    rw [spell,reverse_polar,List.reverse_cons,after,reverse_polar,spell]
    simp [after,polar_append]
  | cons n ns ih =>
    rw [spell_cons,List.reverse_append,ih,reverse_polar,List.reverse_cons,List.reverse_cons,spell_snoc]
    simp

theorem paint_reverse {w : Word} {xs : List Site} (h : xs.length = w.length) :
    paint w.reverse xs.reverse = paint w xs := by
  induction w generalizing xs with
  | nil =>
    rw [List.eq_nil_of_length_eq_zero h]
    rfl
  | cons a w ih =>
    cases xs with
    | nil => simp at h
    | cons x xs =>
      simp only [List.length_cons,Nat.succ.injEq] at h
      rw [List.reverse_cons,List.reverse_cons,paint_append (by simp [h]),ih h]
      cases a <;> simp [paint]

theorem Walk.flip {l r : ℕ} {ns : List ℕ} {xs : List Site}
    (h : Walk (spell r ns.reverse l) xs) :
    ∃ g : Walk (spell l ns r) xs.reverse, g.fold.score = h.fold.score := by
  have v := h.reverse
  rw [spell_reverse,List.reverse_reverse] at v
  refine ⟨v,?_⟩
  have p := paint_reverse h.size
  rw [spell_reverse,List.reverse_reverse] at p
  have a := v.score
  have b := h.score
  rw [p,bonds_spell] at a
  rw [bonds_spell,List.map_reverse,zeros,List.count_reverse] at b
  unfold zeros at a
  omega

theorem Plan.backward {b : Plan} {ns : List ℕ} {s : ℕ}
    (h : b.Valid (ns.map flag).reverse s) (l r : ℕ) :
    ∃ walk : Walk (spell l ns r) (b.render r ns.reverse l).reverse, s ≤ walk.fold.score := by
  rw [← List.map_reverse] at h
  obtain ⟨w,e⟩ := Plan.realize h r l
  obtain ⟨g,q⟩ := w.flip
  exact ⟨g,q.symm ▸ e⟩

end Ratio
