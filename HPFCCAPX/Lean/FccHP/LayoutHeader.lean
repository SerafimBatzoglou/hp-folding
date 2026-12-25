module

public import FccHP.LayoutPolynomial

/-! Serialize the three dimensions in the exact unary prefix used by Format.Input.pack. -/
@[expose] public section
namespace FccHP.Layout
open Source Verifier Protect NPComplete.CookLevin
open Format (Data)
variable {D : Source.Device} {d r k n m t : ℕ} {X Y : Type}

open Scan

def header (t n m : ℕ) := Format.unaries t ++ (Format.unaries n ++ Format.unaries m)

theorem header_length (t n m : ℕ) :
    (header t n m).length = t+n+m+3 := by
  change (Format.unary.write t ++ (Format.unary.write n ++ Format.unary.write m)).length = _
  simp only [List.length_append,Format.length_nat]
  omega

theorem head_bit (a : Data) (n i : ℕ) :
    cell (Format.unaries n ++ a) i =
      if i < n then 1 else if i = n then 0 else cell a (i-(n+1)) := by
  induction n generalizing i with
  | zero => cases i <;> rfl
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i =>
      change cell (Format.unaries n ++ a) i = _
      rw [ih]
      simp

theorem bit_header (t n m i : ℕ) (h : i < t+n+m+3) :
    cell (header t n m) i =
      flag (i ≠ t ∧ i ≠ t+n+1 ∧ i ≠ t+n+m+2) := by
  unfold header
  rw [head_bit,head_bit,← List.append_nil (Format.unaries m),head_bit]
  unfold flag
  split_ifs <;> omega

def miss (x : Term) : Term := .op .eq (.op .eq (.reg 0) x) (.num 0)

def markers (x y z : Term) :=
  Term.op .both (miss x) (.op .both (miss y) (miss z))

theorem marks (u a : Data) (x y z : Term) (i : ℕ) :
    Stream.bit (markers x y z) u a i =
    flag (i ≠ x.eval u a (fun _ => i) ∧ i ≠ y.eval u a (fun _ => i) ∧
      i ≠ z.eval u a (fun _ => i)) := by
  simp only [Stream.bit,markers,miss,Term.eval]
  simp only [Op.apply]
  have map {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) : flag p = flag q :=
    if_congr h rfl rfl
  apply map
  simp only [Scan.Program.flag_one,Scan.Program.flag_zero,ne_eq]
end FccHP.Layout
