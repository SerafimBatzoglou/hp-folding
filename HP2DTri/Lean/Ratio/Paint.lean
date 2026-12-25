module
public import Ratio.Detour
public import Ratio.Touches

/-! Construct a fold from the list of occupied sites in chain order,
and identify the H set whose induced edges determine its score. -/
@[expose] public section
namespace Ratio
open Letter Finset

def paint : Word → List Site → Finset Site
  | H::w, x::xs => insert x (paint w xs)
  | P::w, _::xs => paint w xs
  | _, _ => ∅

theorem paint_mem {x : Site} {w : Word} {xs : List Site}
    (h : x ∈ paint w xs) : x ∈ xs := by
  induction w generalizing xs with
  | nil => simp [paint] at h
  | cons a w ih =>
    cases xs with
    | nil => simp [paint] at h
    | cons y ys =>
      cases a with
      | H =>
        rcases mem_insert.mp h with rfl|m
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih m)
      | P => exact List.mem_cons_of_mem _ (ih h)

theorem paint_append {w v : Word} {xs ys : List Site} (e : xs.length = w.length) :
    paint (w ++ v) (xs ++ ys) = paint w xs ∪ paint v ys := by
  induction w generalizing xs with
  | nil =>
    have := List.eq_nil_of_length_eq_zero e
    subst xs
    simp [paint]
  | cons a w ih =>
    cases xs with
    | nil => simp at e
    | cons x xs =>
      simp only [List.length_cons, Nat.succ.injEq] at e
      cases a <;> simp [paint,ih e]

theorem paint_polar {xs : List Site} (n : ℕ) (e : xs.length = n)
    (w : Word) (ys : List Site) : paint (polar n w) (xs ++ ys) = paint w ys := by
  induction n generalizing xs with
  | zero => simp_all [polar]
  | succ n ih =>
    cases xs with
    | nil => simp at e
    | cons x xs =>
      simp only [List.length_cons, Nat.succ.injEq] at e
      exact ih e

@[simp] theorem polar_length (n : ℕ) (w : Word) : (polar n w).length = n + w.length := by
  induction n <;> simp [polar, *]
  omega

theorem paint_iff {w : Word} {xs : List Site} (e : xs.length = w.length) (x : Site) :
    x ∈ paint w xs ↔ ∃ i : ℕ, ∃ h : i < w.length, w[i] = H ∧ xs[i] = x := by
  induction w generalizing xs with
  | nil =>
    have := List.eq_nil_of_length_eq_zero e
    subst xs
    simp [paint]
  | cons a w ih =>
    cases xs with
    | nil => simp at e
    | cons y ys =>
      simp only [List.length_cons,Nat.succ.injEq] at e
      have m : x ∈ paint (a::w) (y::ys) ↔ (a=H ∧ y=x) ∨ x ∈ paint w ys := by
        cases a <;> simp [paint,eq_comm]
      rw [m,ih e]
      constructor
      · rintro (⟨eq,eq'⟩|⟨i,h,h₁,h₂⟩)
        · exact ⟨0,by simp,eq,eq'⟩
        · exact ⟨i+1,by simp [h],h₁,h₂⟩
      · rintro ⟨_|i,h,h₁,h₂⟩
        · exact .inl ⟨h₁,h₂⟩
        · exact .inr ⟨i,by simpa using h,h₁,h₂⟩

structure Walk (w : Word) (xs : List Site) : Prop where
  size : xs.length = w.length
  avoid : xs.Nodup
  step : xs.IsChain Adj

namespace Walk
variable {w v : Word} {xs ys : List Site} (h : Walk w xs)

def fold (h : Walk w xs) : Fold w where
  pos i := xs[i.val]'(h.size.symm ▸ i.isLt)
  avoid := by
    intro i j e
    exact Fin.ext (congrArg (fun i : Fin xs.length => i.val) ((List.nodup_iff_injective_get.mp h.avoid)
      (a₁ := ⟨i.val,by rw [h.size]; exact i.isLt⟩)
      (a₂ := ⟨j.val,by rw [h.size]; exact j.isLt⟩) e))
  step := by
    rintro ⟨i,hi⟩ ⟨j,hj⟩ e
    change i+1 = j at e
    subst j
    exact h.step.getElem i (by rw [h.size]; exact hj)

theorem black (h : Walk w xs) : h.fold.black = paint w xs := by
  ext x
  rw [paint_iff h.size,Fold.black,mem_image]
  constructor
  · rintro ⟨i,m,e⟩
    exact ⟨i.val,i.isLt,mem_hs.mp m,e⟩
  · rintro ⟨i,b,m,e⟩
    exact ⟨⟨i,b⟩,mem_hs.mpr m,e⟩

theorem score (h : Walk w xs) :
    2 * (h.fold.score + (bonds w).card) = (inside (paint w xs)).card := by
  rw [← h.black,← h.fold.ordered_geometric,h.fold.ordered_twice,h.fold.forward_count]

theorem append (h : Walk w xs) (g : Walk v ys)
    (free : ∀ x ∈ xs, ∀ y ∈ ys, x ≠ y)
    (touch : ∀ x ∈ xs.getLast?, ∀ y ∈ ys.head?, Adj x y) :
    Walk (w ++ v) (xs ++ ys) where
  size := by simp [h.size,g.size]
  avoid := List.nodup_append.mpr ⟨h.avoid,g.avoid,free⟩
  step := h.step.append g.step touch

theorem reverse (h : Walk w xs) : Walk w.reverse xs.reverse where
  size := by simp [h.size]
  avoid := by simpa using h.avoid
  step := List.isChain_reverse.mpr (h.step.imp fun _ _ a => a.symm)

end Walk
end Ratio
