module

public import HP3D.Cuts

/-! Express the recursive block stack by a bounded concatenation over
ranks, using only original word slices. -/
@[expose] public section
namespace HP3D.Search
open FccHP Letter

def slice (w : Word) (i m : ℕ) :=
  (w.drop (cut w i)).take (cut w (i+m) - cut w i)

theorem split_body (a : Gaps) (i : ℕ) :
    body a = body (a.take i) ++ body (a.drop i) := by
  rw [← body_add,List.take_append_drop]

theorem width (a : Gaps) (i m : ℕ) :
    offset a (i+m) = offset a i + (body ((a.drop i).take m)).length := by
  simp [offset,List.take_add]

theorem drop_chain (l : ℕ) (a : Gaps) (r i : ℕ) :
    (tails l (core a) r).drop (l + offset (a ++ [0]) i) =
      body ((a ++ [0]).drop i) ++ List.replicate r P := by
  unfold tails
  rw [← body_zero a,split_body (a ++ [0]) i]
  unfold offset
  rw [← List.drop_drop]
  simp

theorem slice_chain (l : ℕ) (a : Gaps) (r i m : ℕ) :
    slice (tails l (core a) r) i m = body (((a ++ [0]).drop i).take m) := by
  rw [slice,cut_chain,cut_chain,width,drop_chain,Nat.add_sub_add_left,Nat.add_sub_cancel_left]
  rw [split_body (List.drop i (a ++ [0])) m,List.append_assoc]
  simp

theorem stack_range (m : ℕ) (f : Gaps → Path) (n : ℕ) (a : Gaps) :
    stack m f n a =
      (List.range n).flatMap (fun j => f ((a.drop (j*m)).take m)) ++
      List.replicate (body (a.drop (n*m))).length up := by
  induction n generalizing a with
  | zero => simp [stack]
  | succ n ih =>
    rw [stack,ih,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map]
    simp [Nat.succ_mul,Nat.add_comm m,List.drop_drop]

def blocks (w : Word) (m : ℕ) := hyd w / m

def assemble (k m : ℕ) (w : Word) :=
  List.replicate (cut w 0) up ++
    ((List.range (blocks w m)).flatMap (fun j =>
      choose true ((k+1)*m) (slice w (j*m) m)) ++
    List.replicate (w.length - cut w (blocks w m*m)) up)

theorem remaining (l : ℕ) (a : Gaps) (r i : ℕ) :
    (tails l (core a) r).length - cut (tails l (core a) r) i =
      (body ((a ++ [0]).drop i)).length + r := by
  rw [cut_chain,← List.length_drop,drop_chain,List.length_append,List.length_replicate]

theorem assembled (k m : ℕ) (w : Word) : assemble k m w = paddedWord m (best k m) w := by
  suffices ∀ d : Shape, assemble k m d.word = paddedWord m (best k m) d.word by
    simpa only [Shape.word_parse] using this (Shape.parse w)
  intro d
  unfold assemble blocks hyd
  rw [paddedWord,Shape.parse_word,Shape.h_word]
  cases d with
  | polar n => simp [Shape.size,Shape.word,cut_pad]
  | chain l a r =>
    simp only [Shape.word,Shape.size,remaining,slice_chain,padded,largePath,stack_range]
    rw [cut_chain,List.replicate_add]
    simp [offset,body,best,List.append_assoc]

end HP3D.Search
