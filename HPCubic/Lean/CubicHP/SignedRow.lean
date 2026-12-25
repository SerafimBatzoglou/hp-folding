module

public import CubicHP.LargeAssembly
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod

/-! The finite input seen by the small optimizer. Positions are
zero-based. Cumulative counts include the final, possibly nonempty,
target, but the final target never earns a direct step. -/
@[expose] public section
namespace CubicHP.Ratio.LocalPlan
open Suffix

def cap (b x : ℕ) : Fin (b+1) := ⟨min b x,by omega⟩

structure Row where
  length : Fin 229
  counts : Fin 229 → Fin 379
  signs : Fin 228 → Bool

namespace Row

def len (r : Row) := r.length.val
def mass (r : Row) (k : ℕ) := (r.counts (cap 228 k)).val
def direct (r : Row) (k : ℕ) := r.signs (cap 227 k) = true
def y (r : Row) (k : ℕ) := r.mass (k+1) - r.mass k

instance (r : Row) (k : ℕ) : Decidable (r.direct k) := inferInstanceAs (Decidable (_ = true))

def raw (r : Row) := (r.length,r.counts,r.signs)

theorem raw_injective : Function.Injective raw := by
  rintro ⟨a,b,c⟩ ⟨d,e,f⟩
  simp [raw]

noncomputable instance : Fintype Row := Fintype.ofInjective raw raw_injective

end Row

noncomputable section

/-- Original retained rank of a primary site. The borrowed initial
slot has the same query as slot one so its target is exactly empty. -/
def slot (p : ℕ → Prop) (i n loan k : ℕ) :=
  tally.locate p n (tally p i + (k-loan))

def total (p : ℕ → Prop) (i n loan k : ℕ) :=
  targets p i (slot p i n loan k)

def sign (p : ℕ → Prop) (time : ℕ → ℕ) (i n loan k : ℕ) :=
  let a := slot p i n loan k
  let b := slot p i n loan (k+1)
  b < n ∧ a+1 < b ∧ time a+2 < time b ∧ time (b-1)+1 = time b

instance (p : ℕ → Prop) (time : ℕ → ℕ) (i n loan k : ℕ) :
    Decidable (sign p time i n loan k) := by unfold sign; dsimp only; infer_instance

def row (p : ℕ → Prop) (time : ℕ → ℕ) (i n loan : ℕ) : Row :=
  ⟨cap 228 (sites p i n + loan),fun k => cap 378 (total p i n loan k.val),
    fun k => decide (sign p time i n loan k.val)⟩

structure Small (p : ℕ → Prop) (i n loan : ℕ) : Prop where
  piece : Piece p i n
  size : sites p i n < 228
  loan_le : loan ≤ 1

variable {p : ℕ → Prop} {time : ℕ → ℕ} {i n j k loan : ℕ}

theorem target_add (p : ℕ → Prop) (a : i ≤ j) (b : j ≤ n) :
    targets p i n = targets p i j + targets p j n := by
  have := delta (p := p) a
  have := delta (p := p) b
  have := delta (p := p) (a.trans b)
  omega

namespace Small

theorem len (h : Small p i n loan) (time : ℕ → ℕ) :
    (row p time i n loan).len = sites p i n + loan := by
  have := h.size
  have := h.loan_le
  simp only [Row.len,row,cap]
  omega

theorem valid (h : Small p i n loan) (a : k < sites p i n + loan) :
    i ≤ slot p i n loan k ∧ slot p i n loan k < n ∧ p (slot p i n loan k) ∧
    tally p (slot p i n loan k) = tally p i + (k-loan) := by
  have := delta (p := p) h.piece.lt.le
  have := h.piece.counts
  have r : tally p i + (k-loan) < tally p n := by omega
  obtain ⟨x,y,z⟩ := tally.locate_spec r
  refine ⟨?_,x,y,z⟩
  exact le_of_not_gt fun l => (Nat.not_lt_of_le (Nat.le_add_right _ _)) ((tally.locate_lt r).mp l)

theorem last (h : Small p i n loan) (a : sites p i n + loan ≤ k) :
    slot p i n loan k = n := by
  have := delta (p := p) h.piece.lt.le
  exact tally.locate_end (by omega)

theorem at_zero (h : Small p i n loan) (a : k ≤ loan) : slot p i n loan k = i := by
  rw [slot,Nat.sub_eq_zero_of_le a,Nat.add_zero]
  exact tally.locate_tally h.piece.lt h.piece.starts

theorem mass (h : Small p i n loan) (time : ℕ → ℕ) (a : k ≤ sites p i n + loan) :
    (row p time i n loan).mass k = total p i n loan k := by
  have := h.loan_le
  have := h.size
  have := h.piece.counts
  have t : total p i n loan k ≤ targets p i n := by
    unfold total
    rcases a.eq_or_lt with e|e
    · rw [h.last e.ge]
    obtain ⟨x,y,_⟩ := h.valid e
    have := target_add p x y.le
    omega
  simp only [Row.mass,row,cap,show min 228 k = k by omega]
  omega

theorem start (h : Small p i n loan) (time : ℕ → ℕ) (a : k ≤ loan) :
    (row p time i n loan).mass k = 0 := by
  rw [h.mass time (by omega),total,h.at_zero a]
  simp [targets]

theorem finish (h : Small p i n loan) (time : ℕ → ℕ) :
    (row p time i n loan).mass (sites p i n + loan) = targets p i n := by
  rw [h.mass time le_rfl,total,h.last le_rfl]

theorem exact_sign (h : Small p i n loan) (time : ℕ → ℕ) (a : k < sites p i n + loan) :
    (row p time i n loan).direct k ↔ sign p time i n loan k := by
  have := h.size
  have := h.loan_le
  simp [Row.direct,row,cap,show min 227 k = k by omega]

theorem before (h : Small p i n loan) (time : ℕ → ℕ) (x : i < j) (y : j ≤ n)
    (a : k < sites p i j + loan) : (row p time i n loan).mass k ≤ targets p i j := by
  have := delta (p := p) x.le
  have := delta (p := p) h.piece.lt.le
  have := tally.mono p y
  have b : k < sites p i n + loan := by omega
  obtain ⟨d,_,_,e⟩ := h.valid b
  have z := tally.before x h.piece.starts
  have r : slot p i n loan k < j := by
    apply (tally.locate_lt (p := p) (n := n) (r := tally p i + (k-loan)) (by omega)).mpr
    omega
  rw [h.mass time b.le,total]
  have := target_add p d r.le
  omega

theorem tail (h : Small p i n loan) (time : ℕ → ℕ) (a : i+1 < n) :
    0 < (row p time i n loan).y (sites p i n + loan - 1) := by
  have := h.piece.counts
  let k := sites p i n + loan - 1
  have b : k < sites p i n + loan := by unfold k; omega
  obtain ⟨d,e,_⟩ := h.valid b
  have t : 0 < targets p (slot p i n loan k) n := by
    rcases d.eq_or_lt with x|x
    · rw [← x]
      exact (h.piece.chunk a).1
    have := h.piece.tail x e
    omega
  have y := target_add p d e.le
  change 0 < (row p time i n loan).y k
  rw [Row.y,show k+1 = sites p i n + loan by unfold k; omega,h.finish,h.mass time b.le,total]
  omega

theorem position (h : Small p i n loan) (time : ℕ → ℕ) (l : loan ≤ k)
    (a : k ≤ sites p i n + loan) :
    slot p i n loan k = i + (k-loan) + (row p time i n loan).mass k := by
  rw [h.mass time a,total]
  rcases a.eq_or_lt with e|e
  · rw [h.last e.ge]
    have := delta (p := p) h.piece.lt.le
    omega
  obtain ⟨d,_,_,f⟩ := h.valid e
  have := delta (p := p) d
  omega

theorem capacity (h : Small p i n loan) (time : ℕ → ℕ) (a : k ≤ sites p i n + loan) :
    3 * (row p time i n loan).mass k ≤ 5 * (k-loan) := by
  rw [h.mass time a,total]
  rcases a.eq_or_lt with e|e
  · rw [h.last e.ge]
    have := h.piece.counts
    omega
  obtain ⟨d,f,_,g⟩ := h.valid e
  have := h.piece.prefix_bound d f.le
  have := delta (p := p) d
  omega

theorem gap (h : Small p i n loan) (time : ℕ → ℕ) (l : loan ≤ k)
    (a : k < sites p i n + loan) :
    slot p i n loan (k+1) = slot p i n loan k + 1 + (row p time i n loan).y k := by
  have x := h.position time l a.le
  have y := h.position time (show loan ≤ k+1 by omega) a
  obtain ⟨_,b,c,d⟩ := h.valid a
  have t : slot p i n loan k < slot p i n loan (k+1) := by
    by_cases e : k+1 < sites p i n + loan
    · have z := (h.valid e).2.2.2
      by_contra! bad
      have := tally.mono p bad
      omega
    rw [h.last (k := k+1) (by omega)]
    exact b
  unfold Row.y
  omega

end Small
end
end CubicHP.Ratio.LocalPlan
