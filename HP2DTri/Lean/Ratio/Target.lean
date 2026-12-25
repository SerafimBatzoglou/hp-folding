module

public import Ratio.Optimum
public import NPComplete.CookLevin.TM0

/-! Specification of the all-length approximation theorem with a fixed bit interface. -/
@[expose] public section
namespace Ratio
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

/-- A bit for each nonzero coordinate and a bit for the common sign. -/
def encode (d : Site) : Bits :=
  [decide (d.1 = 0), decide (d.2 = 0), decide (d.1 < 0 ∨ d.2 < 0)]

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

/-- The same walk must meet both T13 bounds for every competitor. -/
def Guarantee (s t : ℕ) : Prop := 2 * t ≤ 3 * s ∧ 5 * t ≤ 7 * s + 39

theorem Guarantee.weaken {s t u : ℕ} (h : Guarantee s t) (hu : u ≤ t) :
    Guarantee s u := by
  unfold Guarantee at *
  omega

def TwoThirds : Prop :=
  ∃ solve : (w : Word) → Fold w, Timed solve ∧
    ∀ (w : Word) (other : Fold w), Guarantee (solve w).score other.score

theorem against_optimum : TwoThirds ↔
    ∃ solve : (w : Word) → Fold w, Timed solve ∧
      ∀ w, Guarantee (solve w).score (optimum w) := by
  constructor
  · rintro ⟨f,t,h⟩
    exact ⟨f,t,fun w => h w (best_exists w).choose⟩
  · rintro ⟨f,t,h⟩
    exact ⟨f,t,fun w g => (h w).weaken g.le_optimum⟩

end Ratio
