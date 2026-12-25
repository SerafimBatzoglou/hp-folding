module
public import TriAPX.Long

/-! Deterministic synchronization at every length with a fixed alphabet.
All searches run on words of length at most 64 times the binary length
of the input length. This module bounds the enumeration spaces. -/
@[expose] public section
namespace TriAPX.Code
open Finset

abbrev Alphabet := Sym × Sym × Sym

def assemble {h : ℕ} (f : ℕ → Tile h) (v : Tile (2*(32*h))) (i : ℕ) : Alphabet :=
  (concat f i,read v (i % (2*(32*h))),read v ((i+32*h) % (2*(32*h))))

theorem assembled {n h : ℕ} {f : ℕ → Tile h} {v : Tile (2*(32*h))}
    (hp : 0 < h) (sep : Separated f n) (test : Sync (read v) (2*(32*h))) :
    Sync (assemble f v) n := by
  intro a b c ab bc cn M m u
  by_cases big : 32*h ≤ c-a
  · exact long_intervals sep hp m.strict u cn
      (fun _ he => congrArg Prod.fst (m.equal _ he)) big
  apply short_intervals test m.strict u ab bc (le_of_not_ge big)
  intro e he d hd
  have eq := m.equal _ he
  simp only [assemble,Prod.mk.injEq] at eq
  rcases hd with rfl|rfl
  · exact eq.2.1
  exact eq.2.2

def width (n : ℕ) := n.log2+1

/-- The requested string is the prefix [0,n) of this function. -/
def string (n : ℕ) :=
  let h := width n
  assemble (book h n) (short (2*(32*h)))

theorem string_spec (n : ℕ) : Sync (string n) n :=
  assembled (Nat.succ_pos n.log2) (book_spec Nat.lt_log2_self.le) (short_spec _)

/-- Section 2 with the synchronization input discharged. -/
theorem accurate {n : ℕ} {M : Pairs} (matchings : Alignment (string n) n M) :
    3 * (holes n M).card ≤ 4 * (n-M.card) :=
  matchings.deletion (string_spec n)

theorem width_bound {n : ℕ} (hn : 0 < n) : 2^width n ≤ 2*n := by
  rw [width,Nat.pow_succ']
  exact Nat.mul_le_mul_left _ (Nat.log2_self_le hn.ne')

theorem power_bound {n e k : ℕ} (hn : 0 < n) (he : e ≤ width n * k) :
    2^e ≤ (2*n)^k :=
  (Nat.pow_le_pow_right (by decide) he).trans
    ((Nat.pow_mul _ _ _).le.trans (Nat.pow_le_pow_left (width_bound hn) _))

theorem search_bound {n : ℕ} (hn : 0 < n) {t : ℕ} (ht : t ≤ 64*width n) :
    (enumerate q t).length ≤ (2*n)^16384 := by
  rw [enumerated_count,q,←Nat.pow_mul]
  exact power_bound hn (by omega)

theorem diagram_bound {n : ℕ} (hn : 0 < n) {T : Finset ℕ} (ht : T.card ≤ 64*width n) :
    (diagrams T).card ≤ (2*n)^128 := by
  exact (count T).trans (power_bound hn (by omega))

theorem spaces {n : ℕ} (hn : 0 < n) :
    (enumerate q (width n)).length ≤ (2*n)^256 ∧
    (enumerate q (2*(32*width n))).length ≤ (2*n)^16384 ∧
    (∀ T : Finset ℕ, T.card ≤ 64*width n → (diagrams T).card ≤ (2*n)^128) := by
  refine ⟨?_,search_bound hn (by omega),fun _ => diagram_bound hn⟩
  rw [enumerated_count,q,← Nat.pow_mul,Nat.mul_comm,Nat.pow_mul]
  exact Nat.pow_le_pow_left (width_bound hn) _

end TriAPX.Code
