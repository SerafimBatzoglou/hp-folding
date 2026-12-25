module
public import TriAPX.Across

/-! Inductively join evenly spaced crossings by flat runs. The
crossing at index i has physical center (i+1)s. -/
@[expose] public section
namespace TriAPX.Patch
open Finset

structure Grid where
  s : ℤ
  h : ℤ
  y : ℤ
  size : 0 < h ∧ 2*h < s
  cell : ∀ i : ℕ, Across y (((i : ℤ)+1)*s-h) (((i : ℤ)+1)*s+h)

namespace Grid
variable (G : Grid)

def edge (n : ℕ) := (n : ℤ)*G.s+G.h
def left (i : ℕ) := ((i : ℤ)+1)*G.s-G.h

theorem space (i : ℕ) : G.edge i < G.left i := by
  have := G.size
  unfold edge left
  rw [add_mul,one_mul]
  omega

def gap (i : ℕ) := Across.flat G.y (G.space i).le

def beginPath : Across G.y 0 (G.edge 0) :=
  Across.flat G.y (by simp only [edge,Int.natCast_zero,zero_mul,zero_add]; exact G.size.1.le)

def item (i : ℕ) : Across G.y (G.left i) (G.edge (i+1)) where
  path := (G.cell i).path
  start := (G.cell i).start
  finish := by rw [edge,Int.natCast_succ]; exact (G.cell i).finish
  sites m := by rw [edge,Int.natCast_succ]; exact (G.cell i).sites m

def run : (n : ℕ) → Across G.y 0 (G.edge n)
  | 0 => G.beginPath
  | i+1 => ((run i).join (G.gap i)).join (G.item i)

def endPath (n : ℕ) (Z : ℤ) (last : ((n : ℤ)+1)*G.s = Z) : Across G.y (G.edge n) Z :=
  Across.flat G.y ((G.space n).le.trans (by unfold left; rw [last]; have := G.size; omega))

def total (n : ℕ) (Z : ℤ) (last : ((n : ℤ)+1)*G.s = Z) := (G.run n).join (G.endPath n Z last)
def cost (i : ℕ) := (G.cell i).path.len-2*G.h
def elapsed (n : ℕ) := ∑ i ∈ range n, G.cost i

theorem gapLen (i : ℕ) : (G.gap i).path.len = G.left i-G.edge i := rfl

theorem length (n : ℕ) : (G.run n).path.len = G.edge n+G.elapsed n := by
  induction n with
  | zero =>
    change G.edge 0-0 = _
    simp [elapsed]
  | succ i ih =>
    rw [run,Across.joinLen,Across.joinLen,ih,G.gapLen]
    change _+(G.cell i).path.len = _
    unfold elapsed edge left
    rw [sum_range_succ,cost,Int.natCast_succ]
    ring

theorem totalLen {n : ℕ} {Z : ℤ} (last : ((n : ℤ)+1)*G.s = Z) :
    (G.total n Z last).path.len = Z+G.elapsed n := by
  rw [total,Across.joinLen,G.length]
  change _+(Z-G.edge n) = _
  ring

theorem locate {i n : ℕ} (lt : i < n) {t : ℤ} (lo : 0 ≤ t) (hi : t ≤ (G.cell i).path.len) :
    G.left i+G.elapsed i+t ≤ (G.run n).path.len ∧
    (G.run n).path.atTime (G.left i+G.elapsed i+t) = (G.cell i).path.atTime t := by
  induction n with
  | zero => omega
  | succ k ih =>
    rw [run]
    rcases Nat.lt_succ_iff.mp lt |>.eq_or_lt with eq|l
    · subst k
      have a : ((G.run i).join (G.gap i)).path.len = G.left i+G.elapsed i := by
        rw [Across.joinLen,G.length,G.gapLen]; ring
      rw [←a,Across.joinLen]
      exact ⟨add_le_add_right hi _,Across.second _ _ lo⟩
    obtain ⟨b,e⟩ := ih l
    have v := (G.gap k).path.nonneg
    have u := (G.item k).path.nonneg
    have q : G.left i+G.elapsed i+t ≤ ((G.run k).join (G.gap k)).path.len := by
      rw [Across.joinLen]; omega
    rw [Across.joinLen,Across.first _ _ q,Across.first _ _ b,e]
    exact ⟨by omega,rfl⟩

theorem totalAt {i n : ℕ} {Z : ℤ} (last : ((n : ℤ)+1)*G.s = Z)
    (lt : i < n) {t : ℤ} (lo : 0 ≤ t) (hi : t ≤ (G.cell i).path.len) :
    (G.total n Z last).path.atTime (G.left i+G.elapsed i+t) = (G.cell i).path.atTime t :=
  (Across.first _ _ (G.locate lt lo hi).1).trans (G.locate lt lo hi).2

end Grid
end TriAPX.Patch
