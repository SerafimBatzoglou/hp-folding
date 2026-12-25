module

public import FccHP.WordPrintFixed

/-! Append a spacer to each generated strand and remove only the last spacer. This includes the empty list and leaves both ends free. -/
@[expose] public section
namespace FccHP.WordPrint
open Port (endpoint Fast)
open Program NPComplete.CookLevin Coding Seven Alphabet
open Format (Input)
open Column (reindex Read)
open Scan (cell flag)
open Iterate (Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k m n : S → ℕ} {N M K A B D : ℕ} {v l : S → ℕ} {T W : ℕ} {R : ℚ}
variable {r : ℕ} {bits : ℕ} {p g d : S → ℕ} {pos : 0 < bits}

open Format (letters)

def padded (L : Alphabet N M K) (d : ℕ) (ss : List (List (Tag N))) :=
  ss.flatMap (fun x => letters (L.strand x) ++ letters (spacer d))

theorem tail (L : Alphabet N M K) (d : ℕ) (x : List (Tag N)) (xs : List (List (Tag N))) :
    padded L d (x::xs) = letters (L.assemble d (x::xs)) ++ letters (spacer d) := by
  induction xs generalizing x with
  | nil => simp [padded]
  | cons y ys ih =>
    rw [padded,List.flatMap_cons,← padded,ih y,Alphabet.assemble_step]
    simp only [letters,List.map_append,List.append_assoc]

theorem crop (L : Alphabet N M K) (d : ℕ) (ss : List (List (Tag N))) :
    (padded L d ss).take ((padded L d ss).length - d) = letters (L.assemble d ss) := by
  cases ss with
  | nil => simp [padded,letters]
  | cons x xs =>
    rw [tail,List.length_append,Format.letters_length (spacer d),spacer_length,
      Nat.add_sub_cancel,List.take_left]

theorem pad (p : Value src d) : Output src (fun s => letters (spacer (d s))) := by
  have a := Batch.each p (fun _ _ => [false]) (literal _ [false])
  refine a.congr ?_
  intro s
  rw [Issue.joinBits]
  simp [letters,spacer,List.ofFn_const]

theorem trim {L : Alphabet N M K} {ss : S → List (List (Tag N))}
    (a : Value src d) (h : Output src (fun s => padded L (d s) (ss s))) :
    Output src (fun s => letters (L.assemble (d s) (ss s))) :=
  (h.take (h.length.sub a)).congr fun _ => crop _ _ _

end FccHP.WordPrint
