module
public import Ratio.Reversal
public import Ratio.Target

/-! Express the output directly in the local coordinates of each segment. -/
@[expose] public section
namespace Ratio

def delta (xs : List Site) := List.zipWith (fun x y => y-x) xs xs.tail

theorem Walk.moves {w : Word} {xs : List Site} (h : Walk w xs) :
    Ratio.moves h.fold = delta xs := by
  apply List.ext_getElem
  · simp [Ratio.moves,delta,h.size]
  · intro i hi hj
    simp only [Ratio.moves,List.getElem_ofFn,delta,List.getElem_zipWith,
      List.getElem_tail,fold]

theorem delta_pair (a b : Site) (xs : List Site) :
    delta (a::b::xs) = (b-a)::delta (b::xs) := rfl

theorem delta_push {a : Site} {xs : List Site} (h : xs.head? = some a) (p : Site) :
    delta (p::xs) = (a-p)::delta xs := by
  cases xs with
  | nil => contradiction
  | cons b xs => simp at h; subst b; rfl

theorem delta_append {a : Site} {xs : List Site} (h : xs.getLast? = some a) (ys : List Site) :
    delta (xs ++ ys) = delta xs ++ delta (a::ys) := by
  induction xs with
  | nil => contradiction
  | cons p xs ih =>
    cases xs with
    | nil => simp at h; subst p; rfl
    | cons q xs =>
      change delta (p::q::(xs ++ ys)) = _
      rw [delta_pair,delta_pair p q xs]
      exact congrArg (_ :: ·) (ih (by simpa using h))

theorem delta_snoc {a : Site} {xs : List Site} (h : xs.getLast? = some a) (p : Site) :
    delta (xs ++ [p]) = delta xs ++ [p-a] := delta_append h _

theorem delta_reverse (xs : List Site) :
    delta xs.reverse = (delta xs).reverse.map Neg.neg := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b xs =>
      rw [List.reverse_cons,delta_snoc (a := b) (by simp),ih,delta_pair]
      simp

theorem delta_translate (xs : List Site) (p : Site) :
    delta (xs.map (p+·)) = delta xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b xs =>
      change delta ((p+a)::(p+b)::xs.map (p+·)) = _
      rw [delta_pair,delta_pair a b xs,add_sub_add_left_eq_sub]
      exact congrArg (_ :: ·) ih

theorem delta_tail (a d : Site) (r : ℕ) :
    delta (a::tailSites a d r) = List.replicate r d := by
  induction r generalizing a with
  | zero => rfl
  | succ n ih => rw [tailSites,delta_pair,ih,add_sub_cancel_left,List.replicate_succ]

theorem delta_initial (d : Site) (l : ℕ) :
    delta (initial d l) = List.replicate l (-d) := by
  rw [initial,delta_reverse,delta_tail]
  simp

theorem delta_render (m : Move) (p : Site) (n : ℕ) :
    delta (p::m.render p n) = delta (0::m.sites n) := by
  simpa [Move.render] using delta_translate (0::m.sites n) p

end Ratio
