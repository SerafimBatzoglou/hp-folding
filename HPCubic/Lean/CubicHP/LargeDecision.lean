module

public import CubicHP.Double

/-! The actual large decision and its local price bound. The nominal
price does not enter the menu code or affect the placement. -/
@[expose] public section
namespace CubicHP.Ratio.Double
noncomputable section
open Suffix Mixed

def size (p : ℕ → Prop) (n : ℕ) := sites p (prev p n) n
def mass (p : ℕ → Prop) (n : ℕ) := targets p (n - size p n) n

def large (p : ℕ → Prop) (y : ℕ → ℕ) (n u : ℕ) : Decision :=
  let c := before (u/2)
  ⟨c, y n, pay (mass p n - c - 2) 32 (size p n - c)⟩

def choose (p : ℕ → Prop) (y : ℕ → ℕ) (small : Policy) : Policy :=
  fun n u => if 228 ≤ size p n then large p y n u else small n u

def Good (p : ℕ → Prop) (n u : ℕ) (d : Decision) :=
  1 ≤ d.added ∧ d.added ≤ size p n ∧ d.added ≤ 227 ∧
  Local (credit u) ⟨targets p (prev p n) n,d.price,d.payment⟩

variable {p : ℕ → Prop} {n N : ℕ}

theorem positive {a price v : ℕ} (u : ℕ) (h : 3*a+1 ≤ 10*v) :
    Local (credit u) ⟨a,price,v⟩ := by
  have e : v ≠ 0 := by omega
  simp [Local,e]
  omega

theorem good_large (y : ℕ → ℕ) (u : ℕ) (a : Suffix.Piece p (prev p n) n)
    (h : 228 ≤ size p n) : Good p n u (large p y n u) := by
  have c := (phase (u/2)).1
  have z := whole (loan := 0) a (by decide) (by simpa [size] using h) (u/2)
  refine ⟨?_,?_,?_,positive u z.2.1⟩ <;> simp only [large] <;> omega

/-- At most 227 original sites go to the optimizer. This premise is
only about its decisions on states actually reached by the scan. -/
def Small (p : ℕ → Prop) (N : ℕ) (y : ℕ → ℕ) (q : Policy) :=
  ∀ n, 0 < n → n ≤ N → size p n < 228 →
    let u := Policy.input (choose p y q) p n
    Good p n u (q n u)

theorem valid {y : ℕ → ℕ} {q : Policy} (a : Balanced p N) (t : Small p N y q) :
    Policy.Valid (choose p y q) p N := by
  intro j b c
  let u := Policy.input (choose p y q) p j
  change Good p j u (choose p y q j u)
  unfold choose
  split
  · exact good_large _ _ (a.piece b c) (by assumption)
  · exact t j b c (by omega)

/-- The two price-independent offers discharge the long end of the
small menu once dominance of those feasible actions is established. -/
theorem local_191 {i loan v price : ℕ} (a : Suffix.Piece p i n)
    (l : loan ≤ 1) (u s : ℕ) (k : 191 ≤ sites p i n + loan)
    (dominates : ∀ c h j, 3 ≤ c → Offer p i n loan s c h j →
      0 < pay h 16 (sites p i n + loan - c) →
      pay h 16 (sites p i n + loan - c) ≤ v) :
    Local (credit u) ⟨targets p i n,price,v⟩ := by
  obtain ⟨r,w,d,pos⟩ := final_offer a l k s
  have e := dominates _ _ _ r w pos
  apply positive
  omega

end
end CubicHP.Ratio.Double
