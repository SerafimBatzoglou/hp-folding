module
public import Ratio.Solution
public import Mathlib.Data.Fintype.Pi

/-! A table indexed by a bounded number of gap flags is finite even
though the corresponding set of binary inputs is infinite. -/
@[expose] public section
namespace Ratio.Cost

abbrev Key (n : ℕ) := Fin n → Option Flag
def key (n : ℕ) (w : Flags) : Key n := fun i => w[i.val]?

def prepend (n : ℕ) (k : Flag) (a : Key n) : Key n := fun i =>
  if i.val = 0 then some k else a ⟨i.val-1,by omega⟩

theorem key_push (n : ℕ) (k : Flag) (w : Flags) :
    key n (k::w) = prepend n k (key n w) := by
  funext i
  obtain ⟨_ | i,h⟩ := i <;> rfl

theorem key_inj {n : ℕ} {v w : Flags} (a : v.length ≤ n) (b : w.length ≤ n)
    (e : key n v = key n w) : v = w := by
  apply List.ext_getElem?
  intro i
  by_cases h : i < n
  · exact congrFun e ⟨i,h⟩
  rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]

variable {U : Type} {x : U → Bits} {s : U → List ℕ} {w : U → Word}

theorem Solution.lookup (h : Gaps x s) (n : ℕ) (le : ∀ u, (s u).length ≤ n)
    (piece : ∀ {V : Type} (g : V → U) (v : Flags), v.length ≤ n →
      (∀ i, (s (g i)).map flag = v) → Solution (fun i => x (g i)) (fun i => w (g i))) :
    Solution x w := by
  have name := h.scan (key n) (prepend n) (key_push n)
  apply Solution.cases (f := fun u => key n ((s u).map flag)) Machine.Stack.label_inj name
  intro k
  let S := {u // key n ((s u).map flag) = k}
  by_cases ex : Nonempty S
  · obtain ⟨a⟩ := ex
    have bound (u : U) : ((s u).map flag).length ≤ n := by simpa using le u
    apply piece Subtype.val ((s a.val).map flag) (bound a.val)
    intro i
    exact key_inj (bound _) (bound _) (i.property.trans a.property.symm)
  · exact ⟨_,Writes.fixed _ [],fun u => (ex ⟨u⟩).elim⟩

end Ratio.Cost
