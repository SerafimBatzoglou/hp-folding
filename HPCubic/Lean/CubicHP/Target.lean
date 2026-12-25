module

public import CubicHP.Optimum
public import NPComplete.CookLevin.TM0

/-! Specification of the all-length approximation theorem with a fixed bit interface. -/
@[expose] public section
namespace CubicHP.Ratio
open Letter NPComplete.CookLevin

abbrev Bits := List Bool

def letters (w : Word) : Bits := w.map fun c => decide (c = H)
def read (bits : Bits) : Word := bits.map fun b => if b then H else P

@[simp] theorem letters_length (w : Word) : (letters w).length = w.length := by
  simp [letters]

@[simp] theorem letters_read (bits : Bits) : letters (read bits) = bits := by
  induction bits with
  | nil => rfl
  | cons b s ih => cases b <;> simp_all [letters, read]

@[simp] theorem read_letters (w : Word) : read (letters w) = w := by
  induction w with
  | nil => rfl
  | cons b s ih => cases b <;> simp_all [letters, read]

/-- The first two bits select x, y or (when both are false) z.
The last bit indicates a negative step. -/
def encode (d : Site) : Bits :=
  [decide (d.1 ≠ 0), decide (d.2.1 ≠ 0), decide (d.1 + d.2.1 + d.2.2 < 0)]

theorem encode_inj {d e : Site} (hd : d ∈ dirs) (he : e ∈ dirs)
    (h : encode d = encode e) : d = e :=
  (show ∀ v ∈ dirs, ∀ u ∈ dirs, encode v = encode u → v = u by decide) d hd e he h

variable {w : Word}

def moves (f : Fold w) : List Site := List.ofFn fun i : Fin (w.length - 1) =>
  f.pos ⟨i.val+1, by omega⟩ - f.pos ⟨i.val, by omega⟩

theorem moves_mem (f : Fold w) (v : Site) (h : v ∈ moves f) : v ∈ dirs := by
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
  exact f.step _ _ rfl

def output (f : Fold w) : Bits := (moves f).flatMap encode

theorem encode_length (a : List Site) : (a.flatMap encode).length = 3 * a.length := by
  induction a with
  | nil => rfl
  | cons d a ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
    have e : (encode d).length = 3 := rfl
    omega

theorem output_length (f : Fold w) : (output f).length = 3 * (w.length-1) := by
  rw [output,encode_length,moves,List.length_ofFn]

/-- Finite-support deterministic single-tape machine on bits, polynomial in the
full number of residues. The output specifies all steps, so no translation is needed. -/
def Timed (solve : (w : Word) → Fold w) : Prop :=
  Nonempty (TM0ComputableInPolyTime letters id (fun w => output (solve w)))

def Target : Prop :=
  ∃ solve : (w : Word) → Fold w, Timed solve ∧
    ∀ (w : Word) (other : Fold w), 199 * other.score ≤ 500 * (solve w).score

theorem against_optimum : Target ↔
    ∃ solve : (w : Word) → Fold w, Timed solve ∧
      ∀ w, 199 * optimum w ≤ 500 * (solve w).score := by
  constructor
  · rintro ⟨f,t,h⟩
    exact ⟨f,t,fun w => h w (best_exists w).choose⟩
  · rintro ⟨f,t,h⟩
    exact ⟨f,t,fun w g => (Nat.mul_le_mul_left 199 g.le_optimum).trans (h w)⟩

end CubicHP.Ratio
