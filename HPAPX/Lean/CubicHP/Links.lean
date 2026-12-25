module

public import CubicHP.Bridge
public import CubicHP.Word

/-! Count exceptional positions by tracking links between consecutive
    H indices. No geometry enters the exceptional set. -/
@[expose] public section
namespace CubicHP
open Letter

namespace Spell
variable {w : Word} {i j : ℕ}

/-- Either consecutive H, or two H separated by exactly three P. -/
def Link (w : Word) (i j : ℕ) :=
  Hot w i ∧ Hot w j ∧ (j = i+1 ∨
    j = i+4 ∧ ¬ Hot w (i+1) ∧ ¬ Hot w (i+2) ∧ ¬ Hot w (i+3))

def Linked (w : Word) (i : ℕ) :=
  (∃ j, Link w j i) ∧ (∃ j, Link w i j)

theorem hot_append (u v : Word) (k : ℕ) :
    Hot (u ++ v) (u.length + k) ↔ Hot v k := by
  induction u with
  | nil => simp
  | cons a u ih =>
    rw [List.length_cons, Nat.succ_add, List.cons_append, hot_succ]
    exact ih

theorem Link.shift (h : Link w i j) (u : Word) :
    Link (u ++ w) (u.length+i) (u.length+j) := by
  unfold Link
  simp only [Nat.add_assoc, hot_append, Nat.add_right_inj]
  exact h

theorem Linked.shift (h : Linked w i) (u : Word) : Linked (u++w) (u.length+i) := by
  obtain ⟨⟨l,a⟩,⟨r,b⟩⟩ := h
  exact ⟨⟨_,a.shift u⟩,⟨_,b.shift u⟩⟩

theorem index_of_hot (h : Hot w i) : i < w.length := by
  by_contra ne
  rw [Hot,List.getElem?_eq_none (by omega)] at h
  contradiction

theorem P_of_not_hot (n : ¬ Hot w i) (lt : i < w.length) :
    w.get ⟨i,lt⟩ = P := by
  have q : (⟨i,lt⟩ : Idx w) ∉ hs w := fun m => n ((hot_val _).mpr m)
  rw [mem_hs] at q
  cases e : w.get ⟨i,lt⟩ with
  | H => exact False.elim (q e)
  | P => rfl

theorem Link.bridge (h : Link w i j) (gap : j ≠ i+1) :
    ∃ a p q r b : Idx w, a.val = i ∧ b.val = j ∧ p.val = i+1 ∧ r.val+1 = j ∧
      Bridge a p q r b := by
  obtain ⟨hi,hj,e⟩ := h
  obtain ⟨e,n1,n2,n3⟩ := e.resolve_left gap
  have li := index_of_hot hi
  have lj := index_of_hot hj
  refine ⟨⟨i,li⟩,⟨i+1,by omega⟩,⟨i+2,by omega⟩,⟨i+3,by omega⟩,⟨j,lj⟩,
    rfl,rfl,rfl,e.symm,?_⟩
  exact ⟨(hot_val _).mp hi,(hot_val _).mp hj,P_of_not_hot n1 _,P_of_not_hot n2 _,
    P_of_not_hot n3 _,Or.inl rfl,Or.inl rfl,Or.inl rfl,Or.inl e.symm,
    by intro eq; have := congrArg Fin.val eq; dsimp at this; omega⟩

theorem Linked.regular {k : Idx w} (h : Linked w k.val) : Regular k := by
  obtain ⟨⟨l,a⟩,⟨r,b⟩⟩ := h
  intro p step pol
  have cold : ¬ Hot w p.val := by rw [hot_val,mem_hs,pol]; decide
  rcases step with e|e
  · have gap : r ≠ k.val+1 := fun h => cold (by rw [← e,← h]; exact b.2.1)
    obtain ⟨u,v,q,t,z,eu,_,ev,_,br⟩ := b.bridge gap
    rw [Fin.ext eu, Fin.ext (ev.trans e)] at br
    exact ⟨q,t,z,br⟩
  · have gap : k.val ≠ l+1 := by
      intro eq
      apply cold
      rw [show p.val = l by omega]
      exact a.1
    obtain ⟨u,v,q,t,z,_,ez,_,et,br⟩ := a.bridge gap
    rw [Fin.ext ez, Fin.ext (show t.val = p.val by omega)] at br
    exact ⟨q,v,u,br.rev⟩

/-- Leading H is deliberately unpaid until the preceding block is attached. -/
structure Marked (w : Word) (k : ℕ) : Prop where
  zero : ¬ Hot w 0
  one : Hot w 1
  two : Hot w 2
  cover : ∃ E : Finset ℕ, E.card ≤ k ∧ ∀ i, Hot w i → i ≠ 1 → i ∉ E → Linked w i

theorem Marked.bound {k : ℕ} (h : Marked w k) : (exceptional w).card ≤ k+1 := by
  obtain ⟨E,le,good⟩ := h.cover
  have sub : (exceptional w).image Fin.val ⊆ insert 1 E := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨hit,bad⟩ := mem_exceptional.mp hp
    by_contra out
    rw [Finset.mem_insert] at out
    exact bad (good _ ((hot_val _).mpr hit) (fun t => out (.inl t))
      (fun t => out (.inr t))).regular
  have a := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ Fin.val_injective] at a
  exact a.trans ((Finset.card_insert_le ..).trans (Nat.add_le_add_right le _))

end Spell
end CubicHP
