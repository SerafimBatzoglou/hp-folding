module

public import FccHP.TipScan

/-! Exhaustiveness of the tip scan on a guarded substring. Every
reported index is a real P port of a literal visit and conversely. -/
@[expose] public section
namespace FccHP
open Alphabet
variable {w : Word} {q k M o n m : ℕ} {L : Alphabet q k M}
  {i j : Idx w} {a t : Tag q} {xs ys : List (Tag q)} {v : ℕ × ℕ}

theorem Hit.join (lo : o ≤ m) (hi : m ≤ n) :
    Hit L t w o n v ↔ Hit L t w o m v ∨ Hit L t w m n v := by
  constructor
  · rintro ⟨x,eq,l,r,p⟩
    by_cases u : x.val < m
    · exact .inl ⟨x,eq,l,u,p⟩
    · exact .inr ⟨x,eq,by omega,r,p⟩
  · rintro (⟨x,eq,l,r,p⟩|⟨x,eq,l,r,p⟩) <;> exact ⟨x,eq,by omega,by omega,p⟩

theorem Enclosed.ports (h : Enclosed w o (L.strand xs)) :
    v ∈ L.ports t o xs ↔ Hit L t w o (o+(L.strand xs).length) v := by
  induction xs generalizing o with
  | nil =>
    simp only [Alphabet.ports,List.not_mem_nil,strand_nil,List.length_nil,Nat.add_zero,false_iff]
    rintro ⟨_,_,l,r,_⟩
    omega
  | cons a xs ih =>
    have ne : a ≠ a.flip := by
      intro e
      have := congrArg Tag.plus e
      cases z : a.plus <;> simp [Tag.flip,z] at this
    rw [strand_cons,List.length_append,← Nat.add_assoc,
      Hit.join (Nat.le_add_right o _) (Nat.le_add_right _ _),h.at_head.hit,← ih h.tail]
    rw [Alphabet.ports,Alphabet.visitSize_eq]
    by_cases e : t = a.flip
    · subst t
      simp [Ne.symm ne,Prod.ext_iff]
    by_cases g : t = a
    · subst t
      simp [ne,Prod.ext_iff]
    simp [e,g]

theorem Enclosed.port_bound {x : Idx w} (h : Enclosed w o (L.strand xs))
    (lo : o ≤ x.val) (hi : x.val < o+(L.strand xs).length) (mid : Center x)
    (p : L.Port x t n) : o ≤ n ∧ n < o+(L.strand xs).length := by
  obtain ⟨ys,a,zs,rfl,left,right⟩ := h.find_visit lo hi
  have h' := h.at_split
  rw [(h'.inspect left right).2.mp mid] at p
  obtain ⟨b,leg,eq⟩ := p
  rw [strand_append,strand_cons,List.length_append,List.length_append]
  rcases h'.classify leg with ⟨_,l⟩|⟨_,r⟩ <;> omega

end FccHP
