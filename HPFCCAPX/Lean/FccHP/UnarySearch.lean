module

public import FccHP.UnaryPrime

/-! Relate the minimal-prime predicate to the exact increasing list search, including its fallback at zero. -/
@[expose] public section
namespace FccHP.Unary
open Port (endpoint Fast)
open Program NPComplete.CookLevin
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k m n : S → ℕ} {N t : ℕ}

theorem minimal (h : 0 < t) : first t (Protect.search t) := by
  have w := Protect.search_ok h
  refine ⟨⟨w.2.1,w.1⟩,?_⟩
  let l := List.range (2*t+1)
  let p := fun j => decide (t < j ∧ Nat.Prime j)
  change ∀ i : Fin ((l.find? p).getD 2), ¬ (t < i.val ∧ i.val.Prime)
  cases e : l.find? p with
  | none =>
    have r := List.find?_eq_none.mp e (Protect.search t)
      (List.mem_range.mpr (Nat.lt_succ_of_le w.2.2))
    exact False.elim (r (decide_eq_true ⟨w.2.1,w.1⟩))
  | some k =>
    obtain ⟨_,u,v,eq,b⟩ := List.find?_eq_some_iff_append.mp e
    change ∀ i : Fin k, ¬ (t < i.val ∧ i.val.Prime)
    intro i a
    have mem : i.val ∈ l := List.mem_range.mpr
      (i.isLt.trans (List.mem_range.mp (List.mem_of_find?_eq_some e)))
    have ord : List.Pairwise (· < ·) l := List.pairwise_lt_range
    rw [eq,List.pairwise_append] at ord
    rw [eq,List.mem_append,List.mem_cons] at mem
    rcases mem with m|m|m
    · have z := b _ m
      simp [p,a] at z
    · exact i.isLt.ne m
    · exact i.isLt.not_ge ((List.pairwise_cons.mp ord.2.1).1 _ m).le

theorem unique {u v : ℕ} (p : first t u) (q : first t v) : u = v := by
  rcases lt_trichotomy u v with e|e|e
  · exact False.elim (q.2 ⟨u,e⟩ p.1)
  · exact e
  exact False.elim (p.2 ⟨v,e⟩ q.1)

theorem select (h : 0 < t) :
    (∑ j : Fin (2*t+1), flag (first t j.val)*j.val) = Protect.search t := by
  let k : Fin (2*t+1) := ⟨Protect.search t,Nat.lt_succ_of_le (Protect.search_ok h).2.2⟩
  rw [Finset.sum_eq_single k]
  · simp [k,flag,minimal h]
  · intro j _ e
    have no : ¬ first t j.val := fun z => e (Fin.ext (unique z (minimal h)))
    simp [flag,no]
  · simp

theorem search (p : Value src n) : Value src (fun s => Protect.search (n s)) := by
  have a := ((constant src 2).mul p).add (constant src 1)
  have b := bounded a (fun s j => flag (first (n s) j)*j) (by
    intro X r g u j v
    have z := firstCost (Column.reindex p g u) v
    unfold Test at z
    exact z.mul v)
  refine (((constant src 0).lt p).choose b (constant src 2)).congr ?_
  intro s
  split
  · exact select (by assumption)
  · rw [show n s = 0 by omega]; rfl

end FccHP.Unary
