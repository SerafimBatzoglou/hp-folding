module
public import Ratio.Inventory
public import Ratio.Upper

/-! A single certificate covers every expansion of a flag word and of
its reversal, including independent choices of the two tail lengths. -/
@[expose] public section
namespace Ratio

def scan (d : Site) : Inventory → Flags → List Move → Option ℕ
  | a, [], [] => if a.stop d then some 0 else none
  | a, k::ks, m::ms =>
    if a.ok k m then (scan d (a.next k m) ks ms).map (a.credit k m + ·)
    else none
  | _, _, _ => none

theorem scan_sound {a : Inventory} {d : Site} {ks : Flags} {ms : List Move} {s : ℕ}
    (h : scan d a ks ms = some s) : a.frame.Sequence ks ms d s := by
  induction ks generalizing a ms s with
  | nil =>
    cases ms with
    | nil =>
      rw [scan] at h
      split at h
      · cases h
        exact .done (a.stop_ok (by assumption))
      · contradiction
    | cons => contradiction
  | cons k ks ih =>
    cases ms with
    | nil => contradiction
    | cons m ms =>
      rw [scan] at h
      split at h
      · obtain ⟨t,g,rfl⟩ := Option.map_eq_some_iff.mp h
        exact .more (a.step_ok (by assumption)) (ih g)
      · contradiction

structure Layout where
  word : Flags
  plan : Plan
  credit : ℕ

namespace Layout
variable (b : Layout)

def check : Bool :=
  decide (b.plan.first ∈ dirs) &&
    decide (scan b.plan.last (Inventory.init b.plan.first) b.word b.plan.moves = some b.credit) &&
    decide (2 * upper b.word ≤ 3 * b.credit) &&
    decide (2 * upper b.word.reverse ≤ 3 * b.credit)

theorem checked (h : b.check) :
    b.plan.Valid b.word b.credit ∧ 2 * upper b.word ≤ 3 * b.credit ∧
      2 * upper b.word.reverse ≤ 3 * b.credit := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨dir,ok⟩,a⟩,c⟩ := h
  exact ⟨⟨_,Inventory.init_ok dir,scan_sound ok⟩,a,c⟩

def render (rev : Bool) (l : ℕ) (ns : List ℕ) (r : ℕ) :=
  if rev then (b.plan.render r ns.reverse l).reverse else b.plan.render l ns r

def flags (rev : Bool) : Flags := if rev then b.word.reverse else b.word

theorem guarantee (h : b.check) (rev : Bool) (l r : ℕ) (ns : List ℕ)
    (e : ns.map flag = b.flags rev) :
    ∃ w : Walk (spell l ns r) (b.render rev l ns r),
      b.credit ≤ w.fold.score ∧ ∀ f : Fold (spell l ns r), 2 * f.score ≤ 3 * w.fold.score := by
  obtain ⟨valid,front,back⟩ := b.checked h
  have ok : ∃ w : Walk (spell l ns r) (b.render rev l ns r), b.credit ≤ w.fold.score := by
    cases rev with
    | false =>
      change ns.map flag = b.word at e
      rw [← e] at valid
      exact Plan.realize valid l r
    | true =>
      change ns.map flag = b.word.reverse at e
      have eq := congrArg List.reverse e
      rw [List.reverse_reverse] at eq
      rw [← eq] at valid
      exact Plan.backward valid l r
  obtain ⟨w,le⟩ := ok
  refine ⟨w,le,fun f => ?_⟩
  have cap := f.upper_bound
  rw [e] at cap
  cases rev <;> simp [flags] at cap <;> omega

end Layout
end Ratio
