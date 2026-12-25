module

public import FccHP.ForwardRows

/-! Half-open spans track the chronological rows. The same
interface works for a single pass and a full excursion. -/
@[expose] public section
namespace FccHP.Seven
open Alphabet
variable {bits : ℕ} {pos : 0 < bits} {d s r e : ℕ} {xs ys : List (Tag (period bits))}

structure Span (pos : 0 < bits) (d s e : ℕ) (xs : List (Tag (period bits))) : Prop where
  lt : s < e
  block : (seven bits pos).Block (clock bits pos d s) (clock bits pos d (e-1)) xs
  size : xs.length ≤ 3*(e-s)

theorem Span.append (l : Span pos d s r xs) (u : Span pos d r e ys) :
    Span pos d s e (xs++ys) := by
  have := l.lt
  have := u.lt
  have edge := clock_join (pos := pos) d (r-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ r)] at edge
  exact ⟨by omega,l.block.append u.block edge,by
    rw [List.length_append]; have := l.size; have := u.size; omega⟩

def single (pos : 0 < bits) (s e : ℕ) := forward pos 0 s (e-s)

def excursion (pos : 0 < bits) (s e : ℕ) :=
  let xs := single pos s e
  xs ++ backwards xs ++ xs

theorem single_span (lt : s < e) : Span pos 0 s e (single pos s e) := by
  have proof := forward_block (pos := pos) 0 s (by omega : 0 < e-s)
  rw [show s+(e-s)-1 = e-1 by omega] at proof
  exact ⟨lt,proof,by simp only [single,forward,List.length_map,List.length_range']; omega⟩

theorem excursion_span (lt : s < e) (begin : s%3 = 0) (finish : e%3 = 0) :
    Span pos 0 s e (excursion pos s e) := by
  have first := (clock_optional (pos := pos) s).2.mpr begin
  have last := (clock_optional (pos := pos) (e-1)).1.mpr (by omega)
  exact ⟨lt,((single_span lt).block.triple first last),by
    simp only [excursion,single,forward,backwards,List.length_append,List.length_reverse,
      List.length_map,List.length_range']; omega⟩

end FccHP.Seven
