module

public import FccHP.WordCost

/-! Compile a sequence of signed visits without internal spacers.
Splits locate visits by the encoded length of the prefix. -/
@[expose] public section
namespace FccHP
open Letter
variable {w u v : Word} {i j : Idx w} {o n m k r s M q : ℕ}
  {L : Alphabet q k M} {a t : Tag q}
variable {xs ys zs : List (Tag q)}

namespace Alphabet

def strand (L : Alphabet q k M) (xs : List (Tag q)) := xs.flatMap L.visit

def Legal (L : Alphabet q k M) (xs : List (Tag q)) :=
  xs.IsChain (fun x y => Tag.Join L.optional x y.flip)

@[simp] theorem strand_nil (L : Alphabet q k M) : L.strand [] = [] := rfl

@[simp] theorem strand_cons (L : Alphabet q k M) (a : Tag q) (xs : List (Tag q)) :
    L.strand (a::xs) = L.visit a ++ L.strand xs := rfl

@[simp] theorem strand_append (L : Alphabet q k M) (xs ys : List (Tag q)) :
    L.strand (xs++ys) = L.strand xs ++ L.strand ys := List.flatMap_append

theorem strand_ends (L : Alphabet q k M) (xs : List (Tag q)) : EndsP (L.strand xs) := by
  induction xs with
  | nil => exact EndsP.nil
  | cons a xs ih => exact EndsP.append (EndsP.visit L a) ih

theorem strand_length (L : Alphabet q k M) (xs : List (Tag q)) :
    (L.strand xs).length ≤ xs.length*(2*M+1) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [strand_cons,List.length_append,List.length_cons,Nat.succ_mul]
    have := L.visit_bound a
    omega

end Alphabet

namespace Enclosed

theorem at_head (h : Enclosed w o (L.strand (a::xs))) : VisitAt w L o a :=
  (h.left (L.strand_ends xs)).visit

theorem tail (h : Enclosed w o (L.strand (a::xs))) :
    Enclosed w (o+(L.visit a).length) (L.strand xs) :=
  h.right (EndsP.visit L a)

theorem at_split (h : Enclosed w o (L.strand (xs++a::ys))) :
    VisitAt w L (o+(L.strand xs).length) a := by
  rw [Alphabet.strand_append] at h
  exact (h.right (L.strand_ends xs)).at_head

theorem find_visit (h : Enclosed w o (L.strand xs)) (lo : o ≤ i.val)
    (hi : i.val < o+(L.strand xs).length) :
    ∃ ys a zs, xs = ys ++ a::zs ∧ o+(L.strand ys).length ≤ i.val ∧
      i.val < o+(L.strand ys).length+(L.visit a).length := by
  induction xs generalizing o with
  | nil => simp at hi; omega
  | cons a xs ih =>
    rw [Alphabet.strand_cons,List.length_append] at hi
    by_cases b : i.val < o+(L.visit a).length
    · exact ⟨[],a,xs,rfl,by simpa,by simpa⟩
    obtain ⟨ys,t,zs,e,l,u⟩ := ih h.tail (by omega) (by omega)
    exact ⟨a::ys,t,zs,by rw [e]; rfl,by simpa [Nat.add_assoc] using l,
      by simpa [Nat.add_assoc] using u⟩

end Enclosed
end FccHP
