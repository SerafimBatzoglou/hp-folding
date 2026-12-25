module

public import CubicHP.StackPositions

/-! Recover all original variables by counting votes on real occurrences. Ties and unused variables return one. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Positions

open Amplify Clause Normalize
variable {U R : Type} {k : U → R} {x : U → Tape}
    {p : U → Problem} {o : ∀ u, Occ (p u).rows} {j : ∀ u, Fin (p u).vars}
variable {n : U → ℕ} (pad : ∀ u, (p u).rows ≤ n u) (y : ∀ u, Fin (n u) → Triple)

def Labels (k : U → R) (x : U → Tape) {n : U → ℕ} (y : ∀ u, Fin (n u) → Triple) :=
  ∀ (W : Type) (f : W → U) (z : W → Tape) (a : ∀ w, Fin (n (f w))),
    Fast (fun w => k (f w)) z (fun w => x (f w)) →
    Count (fun w => k (f w)) z (fun w => (a w).val) →
    Selects (fun w => k (f w)) z (fun w => y (f w) (a w))

theorem zeros (h : Supplies k x p) (w : Count k x (fun u => (j u).val)) (a : Labels k x y) :
    Count k x (fun u =>
      (Edges.zeros (layout (p u)) (copies (p u) (pad u) (y u)) (j u)).card) := by
  let pred := fun u (i : Occ (p u).rows) =>
    (layout (p u)).var i = j u ∧ row (p u) (pad u) (y u) i.1 i.2 = 0
  have count : Count k x (fun u => (Finset.univ.filter (pred u)).card) := by
    apply Count.filter (fun u => slots (p u)) pred (h.rows.mul (.const k x 3))
    intro V f z e src ix
    have q : Supplies _ _ (fun v => p (f v)) := src.trans (Fast.pull h f)
    have same := match_var (j := fun v => j (f v)) (o := e) q (Pins.count_from w src) ix
    obtain ⟨r,c⟩ := unpack (p := fun v => p (f v)) (o := e) ix
    have t := a V f z (fun v => (e v).1.castLE (pad (f v))) src r
    have bit := (t.pair c).truth (fun p => decide (p.1 p.2 = 0))
    apply (same.andBits bit).congr
    intro v
    apply congrArg (fun b => [b])
    apply Bool.eq_iff_iff.mpr
    rw [Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq]
    rfl
  apply count.congr
  intro u
  simp only [Edges.zeros,fiber,Finset.filter_filter,Normalize.bit_at,pred]

theorem vote (h : Supplies k x p) (w : Count k x (fun u => (j u).val)) (a : Labels k x y) :
    Selects k x (fun u => Normalize.back (p u) (pad u) (y u) (j u)) := by
  have t := ((Count.const k x 2).mul (zeros pad y (j := j) h w a)).le (total (j := j) h w)
  have e := (Selects.bit t).map (fun b => if b then (1 : Bit) else 0)
  simpa only [Normalize.back,Edges.round,decide_eq_true_eq] using e

theorem recover (h : Supplies k x p) (a : Labels k x y) :
    Fast k x (fun u => binary (List.ofFn (Normalize.back (p u) (pad u) (y u)))) := by
  apply Fast.assignment h.vars
  intro V f z i src idx
  have q : Supplies _ _ (fun v => p (f v)) := src.trans (Fast.pull h f)
  apply vote (fun v => pad (f v)) (fun v => y (f v)) (j := i) q idx
  intro W g t v r s
  exact a W (f ∘ g) t v (r.trans (src.pull g)) s

end CubicHP.Machine.Stack.Positions
