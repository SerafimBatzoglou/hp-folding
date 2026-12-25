module

public import FccHP.ScanExcursion

/-! A compositional semantic certificate for a list of signed tags.
It applies wherever the encoded list occurs with the P guards. -/
@[expose] public section
namespace FccHP.Seven
open Alphabet
variable {bits : ℕ} {pos : 0 < bits} {w : Word} {l m r s t o e a b c d i j : ℕ}
  {A B C : ℕ → Idx w} {x y : Idx w} {xs ys : List (Tag (period bits))}

def Decodes (pos : 0 < bits) (l r : ℕ) (xs : List (Tag (period bits))) :=
  ∀ ⦃w : Word⦄ ⦃o : ℕ⦄, Enclosed w o ((seven bits pos).strand xs) →
    Scan pos w l r o (o+((seven bits pos).strand xs).length)

theorem Decodes.append (p : Decodes pos l m xs) (q : Decodes pos m r ys) :
    Decodes pos l r (xs++ys) := by
  intro w o h
  rw [strand_append] at h
  rw [strand_append,List.length_append,← Nat.add_assoc]
  exact (p (h.left (strand_ends _ _))).append (q (h.right (strand_ends _ _)))

theorem render_single (lt : l < r) :
    (seven bits pos).Render (calendar bits pos) l r false (single pos l r) ∧
    (seven bits pos).Render (calendar bits pos) l r true (backwards (single pos l r)) := by
  have both := render_both (seven bits pos) (calendar bits pos) l (r-l) (by omega)
  rw [Nat.add_sub_of_le lt.le] at both
  exact both

theorem read_forward (lt : l < r)
    (h : Enclosed w o ((seven bits pos).strand (single pos l r))) :
    ∃ A : ℕ → Idx w, Course pos l r o (o+((seven bits pos).strand (single pos l r)).length)
      o (o+((seven bits pos).strand (single pos l r)).length-1) A :=
  (render_single lt).1 h

theorem decode_single (lt : l < r) (top : r ≤ 108*bits) :
    Decodes pos l r (single pos l r) := by
  intro w o h
  obtain ⟨A,p⟩ := read_forward lt h
  exact scan_single p top

theorem read_loop (lt : l < r)
    (h : Enclosed w o ((seven bits pos).strand (excursion pos l r))) :
    ∃ (a b : ℕ) (A B C : ℕ → Idx w),
      Loop pos l r o a b (o+((seven bits pos).strand (excursion pos l r)).length) A B C := by
  let x := single pos l r
  let L := seven bits pos
  change Enclosed w o (L.strand (x ++ backwards x ++ x)) at h
  rw [strand_append] at h
  have h₁ := h.left (L.strand_ends _)
  have h₂ := h.right (L.strand_ends _)
  rw [strand_append] at h₁ h₂
  obtain ⟨A,p⟩ := (render_single lt).1 (h₁.left (L.strand_ends _))
  obtain ⟨B,q⟩ := (render_single lt).2 (h₁.right (L.strand_ends _))
  obtain ⟨C,t⟩ := (render_single lt).1 h₂
  simp only [excursion,strand_append,List.length_append,← Nat.add_assoc] at t ⊢
  exact ⟨_,_,A,B,C,p,q,t⟩

theorem decode_excursion (lt : l < r) (top : r ≤ 108*bits) :
    Decodes pos l r (excursion pos l r) := by
  intro w o h
  obtain ⟨_,_,_,_,_,p⟩ := read_loop lt h
  exact p.scan top

end FccHP.Seven
