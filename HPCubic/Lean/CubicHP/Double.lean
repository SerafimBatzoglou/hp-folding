module

public import CubicHP.PieceLedger

/-! Doubles near the end of a piece. Count witnesses on the original
interval even if the optimizer input includes a borrowed initial site. -/
@[expose] public section
namespace CubicHP.Ratio.Double
open Suffix
noncomputable section

/-- A double with h+2 early omitted sites and h+4 later secondary
witnesses. The branch starts after c-1 sites at incoming rank s. -/
structure Offer (p : ℕ → Prop) (i n loan s c h j : ℕ) : Prop where
  inside : i < j ∧ j < n
  rank : (s + c - 1) % 4 = 2
  reserve : 2 ≤ c
  anchors : c + (h+2) ≤ sites p i j + loan
  later : h + 4 ≤ targets p j n
  large : 18 ≤ h

def before (s : ℕ) := 2 + (5 - s % 4) % 4
def second (s : ℕ) := 3 + (4 - s % 4) % 4

theorem phase (s : ℕ) :
    (2 ≤ before s ∧ before s ≤ 5 ∧ (s+before s-1)%4 = 2) ∧
    (3 ≤ second s ∧ second s ≤ 6 ∧ (s+second s-1)%4 = 2) := by
  unfold before second
  omega

def pay (h fee omitted : ℕ) := 6*h - (fee + 3*omitted)

theorem high {l a : ℕ} (k : 228 ≤ l) (b : 3*a ≤ 5*l) :
    3*a+1 ≤ 10*(6*(5*l/8) - (3*l+53)) := by
  rcases show l = 228 ∨ l = 229 ∨ l = 230 ∨ l = 231 ∨ l = 232 ∨ l = 233 ∨ 234 ≤ l
    by omega with rfl|rfl|rfl|rfl|rfl|rfl|h <;> omega

theorem middle {l a q : ℕ} (k : 191 ≤ l) (b : 3*a ≤ 5*l)
    (t : l ≤ q+6) : 3*a+1+115 ≤ 10*pay (5*(q+2)/8+1-4) 16 q := by
  unfold pay
  omega

variable {p : ℕ → Prop} {i n loan z : ℕ}

theorem supply (a : Piece p i n) (b : loan ≤ 1) (l : 191 ≤ sites p i n + loan)
    (h : 0 < z) (u : z ≤ sites p i n + loan) :
    i < n-z ∧ n-z < n ∧ 5*z/8+1 ≤ targets p (n-z) n ∧
    sites p i (n-z) + z = sites p i n + targets p (n-z) n := by
  have x := a.counts
  have y := delta (p := p) a.lt.le
  have lower : i < n-z := by omega
  have upper : n-z < n := by omega
  have := a.tail lower upper
  have := delta (p := p) lower.le
  have := delta (p := p) upper.le
  omega

/-- The original large action, also available at 227 sites with a loan.
At least the required payment is obtained even at price zero. -/
theorem whole (a : Piece p i n) (b : loan ≤ 1) (l : 228 ≤ sites p i n + loan) (s : ℕ) :
    let len := sites p i n + loan
    let j := n-len
    let c := before s
    let h := targets p j n - c - 2
    Offer p i n loan s c h j ∧
    3*targets p i n + 1 ≤ 10*pay h 32 (len-c) ∧
    0 < pay h 32 (len-c) := by
  obtain ⟨f,g,m,e⟩ := supply a b (by omega) (by omega : 0 < sites p i n + loan) le_rfl
  have r := (phase s).1
  have y := a.counts
  have := high (a := targets p i n) l (by omega)
  dsimp only
  unfold pay
  exact ⟨⟨⟨f,g⟩,r.2.2,r.1,by omega,by omega,by omega⟩,by omega,by omega⟩

/-- With two reserves, try just four consecutive omission counts
len-6 through len-3. One has the right phase and suffices by itself. -/
theorem final_offer (a : Piece p i n) (b : loan ≤ 1) (l : 191 ≤ sites p i n + loan)
    (s : ℕ) :
    let len := sites p i n + loan
    let c := second s
    let q := len-c
    let h := 5*(q+2)/8+1-4
    let j := n-(q+2)
    3 ≤ c ∧ Offer p i n loan s c h j ∧
    3*targets p i n + 1 + 115 ≤ 10*pay h 16 q ∧
    0 < pay h 16 q := by
  have r := (phase s).2
  have y := a.counts
  let q := sites p i n + loan - second s
  obtain ⟨f,g,m,e⟩ := supply a b l (by omega : 0 < q+2) (by unfold q; omega)
  have d := middle (a := targets p i n) (q := q) l (by omega) (by unfold q; omega)
  dsimp only
  unfold q at *
  refine ⟨r.1,⟨⟨f,g⟩,r.2.2,by omega,by omega,by omega,by omega⟩,d,by omega⟩

end
end CubicHP.Ratio.Double
