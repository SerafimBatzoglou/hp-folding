module

public import CubicHP.PhysicalCredit

/-! Read the supply and the two special exit tests for a single branch
directly from the physical schedule. No access to the old signed row
will be needed by the drawing algorithm. -/
@[expose] public section
namespace CubicHP.Ratio.LocalPlan.Timing
open Arm Suffix
noncomputable section

def atP (c : Timing) (i j : ℕ) := primaryAt c.primary c.limit (c.index i+j)
def between (c : Timing) (i j : ℕ) := c.atP i (j+1) - c.atP i j - 1
def tight (c : Timing) (i j : ℕ) :=
  c.time (c.atP i (j+1)-1)+1 = c.time (c.atP i (j+1))

/-- The three consecutive runs used by the timed octet. -/
def octet (c : Timing) (i : ℕ) :=
  let a := c.between i 0
  let b := c.between i 1
  let d := c.between i 2
  (7 ≤ a ∧ 7 ≤ d) ∨ (4 ≤ a ∧ 6 ≤ b ∧ 6 ≤ d) ∨ (6 ≤ a ∧ 6 ≤ b ∧ 4 ≤ d) ∨
    (a = 3 ∧ ¬c.tight i 0 ∧ 6 ≤ b ∧ 6 ≤ d) ∨
    (d = 3 ∧ ¬c.tight i 2 ∧ 6 ≤ a ∧ 6 ≤ b)

/-- The available alternatives depend only on primary counts, actual
times and the earned credit. The paired cases may use a secondary H
from the first run as an extra witness. -/
inductive Alternative (c : Timing) (i : ℕ) : ℕ → Prop where
  | plain {h} : 0 < h → c.Pool i h (h+1) → Alternative c i (2*h-1)
  | tip {h} : 0 < h → c.Pool i h (h+2) → Alternative c i (2*h)
  | extra {h} : 2 ≤ h → h ≤ 28 → c.Pool i h (h+3) → Alternative c i (2*h+1)
  | coupled {h} : 0 < h → h ≤ 3 → 3 ≤ c.between i 0 →
      c.Pool i h (h+2) → Alternative c i (2*h+1)
  | boost {h} : 0 < h → h ≤ 3 → (4 ≤ c.between i 0 ∨ (c.between i 0 = 3 ∧ ¬c.tight i 0)) →
      c.Pool i h (h+3) → Alternative c i (2*h+2)
  | unit {h} : 0 < h → h ≤ 3 → c.between i 0 = 3 → c.tight i 0 →
      c.Pool i h (h+3) → Alternative c i (2*h+2)
  | eight : c.index (i+1) = c.index i+3 → c.octet i → Alternative c i 8

variable {c : Timing} {z i j n a b s q h r : ℕ} {ys : Tags}

/-- A fragment of the short-piece row between two surviving markers. -/
structure Slice (c : Timing) (i a n b s q : ℕ) : Prop where
  range : i+1 < c.count
  last : c.source (i+1) < c.raw.length
  small : Small c.primary a n b
  end_le : n ≤ c.limit
  loan : b ≤ tally c.primary a
  start : b ≤ s
  stop : s+1+q ≤ sites c.primary a n+b
  left : c.index i = tally c.primary a-b+s
  right : c.index (i+1) = c.index i+1+q

def signed (c : Timing) (a n b : ℕ) := row c.primary c.time a n b

namespace Slice
variable (f : c.Slice i a n b s q)
include f

theorem point (l : s+j < sites c.primary a n+b) :
    c.atP i j = slot c.primary a n b (s+j) := by
  have := f.start
  rw [atP,f.left,Nat.add_assoc,f.small.raw_eq f.end_le f.loan (by omega) l]

theorem lower (l : s+j ≤ sites c.primary a n+b) :
    slot c.primary a n b (s+j) ≤ c.atP i j := by
  have := f.start
  rw [atP,f.left,Nat.add_assoc]
  exact f.small.raw_le f.end_le f.loan (by omega) l

theorem run (l : j ≤ q) : (c.signed a n b).y (s+j) ≤ c.between i j := by
  have := f.stop
  have := f.start
  have e := f.small.gap c.time (k := s+j) (by omega) (by omega)
  have k := f.lower (j := j+1) (by omega)
  rw [← Nat.add_assoc] at k
  unfold between signed
  rw [f.point (j := j) (by omega)]
  omega

theorem internal (g : c.Good z) (l : s+j+1 < (c.signed a n b).len)
    (m : 3 ≤ (c.signed a n b).y (s+j)) :
    (c.signed a n b).y (s+j) = c.between i j ∧
    ((c.signed a n b).direct (s+j) ↔ c.tight i j) := by
  unfold signed at *
  rw [f.small.len] at l
  have := f.start
  have e := f.small.gap c.time (k := s+j) (by omega) (by omega)
  have v := f.point (j := j+1) (by omega)
  rw [← Nat.add_assoc] at v
  have y := f.small.valid l
  have t := g.distance (i := slot c.primary a n b (s+j)) (j := slot c.primary a n b (s+j+1))
    (by omega) (y.2.1.trans_le f.end_le)
  unfold between tight
  rw [v,f.point (by omega),f.small.exact_sign c.time (by omega)]
  simp only [sign]
  exact ⟨by omega,fun x => x.2.2.2,fun x => ⟨y.2.1,by omega,by omega,x⟩⟩

theorem pool (g : c.Good z) (l : h ≤ q)
    (m : (c.signed a n b).mass (s+h)+r ≤ (c.signed a n b).mass (s+1+q)) :
    c.Pool i h r := by
  have := f.stop
  have := f.start
  have := f.right
  have low := f.point (j := h) (by omega)
  have bound := f.lower (j := 1+q) (by omega)
  rw [← Nat.add_assoc] at bound
  have e := f.small.position c.time (k := s+h) (by omega) (by omega)
  have v := f.small.position c.time (k := s+1+q) (by omega) f.stop
  have k := (g.real f.range f.last).1
  have y := pos_tally c.primary (N := c.limit) (k := c.index i+h) (by change _ ≤ c.total; omega)
  have yp := pos_tally c.primary k.le
  have d := Clip.complementary c.primary (c.atP i h)
  have p := Clip.complementary c.primary (c.site (i+1))
  have z : c.atP i (1+q) = c.site (i+1) := by rw [atP,site,f.right,Nat.add_assoc]
  rw [z] at bound
  refine ⟨f.range,by omega,?_⟩
  rw [shrink,ite_eq_left f.last,Nat.add_zero]
  unfold signed at m
  unfold atP at d low
  unfold site at p bound
  unfold secondary site
  omega

theorem pooled (g : c.Good z) (l : r ≤ (c.signed a n b).y (s+q)) : c.Pool i q r := by
  apply f.pool g le_rfl
  have l1 := f.small.input c.time
  have h := f.stop
  have e : s+q+1 ≤ (row c.primary c.time a n b).len := by rw [f.small.len]; omega
  have := l1.mono (show s+q ≤ s+q+1 by omega) e
  rw [show s+1+q = s+q+1 by omega]
  unfold Row.y signed at *
  omega

theorem eight (g : c.Good z) (eq : q = 2) (w : Kind.timed (c.signed a n b) s) :
    c.octet i := by
  subst q
  have r0 := f.run (by decide : 0 ≤ 2)
  rw [Nat.add_zero] at r0
  have r1 := f.run (by decide : 1 ≤ 2)
  have r2 := f.run (by decide : 2 ≤ 2)
  have k : s+3 ≤ (c.signed a n b).len := by
    unfold signed
    rw [f.small.len]
    have := f.stop
    omega
  unfold Kind.timed at w
  unfold octet
  dsimp only at w ⊢
  rcases w with h|h|h|⟨d,v,t⟩|⟨l,d,v,t⟩
  · exact .inl (by omega)
  · exact .inr (.inl (by omega))
  · exact .inr (.inr (.inl (by omega)))
  · have m := f.internal g (j := 0) (by omega) d.ge
    exact .inr (.inr (.inr (.inl ⟨m.1.symm.trans d,mt m.2.mpr v,by omega⟩)))
  have m := f.internal g (j := 2) l d.ge
  exact .inr (.inr (.inr (.inr ⟨m.1.symm.trans d,mt m.2.mpr v,by omega⟩)))

end Slice
end
end CubicHP.Ratio.LocalPlan.Timing
