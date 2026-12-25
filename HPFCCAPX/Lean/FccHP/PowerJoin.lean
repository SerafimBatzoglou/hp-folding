module

public import FccHP.PowerSum

/-! Enumerate a path by an initial portion, a middle step, a final portion and padding. -/
@[expose] public section
namespace FccHP.Power
open Expander Mix
variable {X I A : Type} {n a b c t : ℕ}

abbrev Parts (X I : Type) (a b c : ℕ) := (X × Path I a) × I × Path I b × Path I c

def join (h : a+(b+c+1) = n) : Parts X I a b c ≃ Walk X I n :=
  let post := ((Equiv.refl I).prodCongr (Fin.appendEquiv b c)).trans
    (Fin.consEquiv (fun _ : Fin (b+c+1) => I))
  let word := ((Equiv.refl (Path I a)).prodCongr post).trans (Fin.appendEquiv a (b+c+1))
  (Equiv.prodAssoc _ _ _).trans ((Equiv.refl X).prodCongr
    (word.trans ((finCongr h).arrowCongr (Equiv.refl I))))

theorem join_start (h : a+(b+c+1) = n) (d : Parts X I a b c) :
    (join h d).1 = d.1.1 := rfl

theorem join_word (d : Parts X I a b c) :
    (join rfl d).2 = Fin.append d.1.2 (Fin.cons d.2.1 (Fin.append d.2.2.1 d.2.2.2)) := by rfl

theorem join_pre (h : a+(b+c+1) = n) (d : Parts X I a b c) :
    piece (join h d) 0 a (by omega) = d.1.2 := by
  subst n
  funext i
  unfold piece
  rw [join_word,show (⟨0+i.val,_⟩ : Fin (a+(b+c+1))) = Fin.castAdd _ i by ext; simp,
    Fin.append_left]

theorem join_mid (h : a+(b+c+1) = n) (d : Parts X I a b c) :
    (join h d).2 ⟨a,by omega⟩ = d.2.1 := by
  subst n
  rw [join_word,show (⟨a,_⟩ : Fin (a+(b+c+1))) = Fin.natAdd a 0 from rfl,
    Fin.append_right,Fin.cons_zero]

theorem join_post (h : a+(b+c+1) = n) (d : Parts X I a b c) :
    piece (join h d) (a+1) b (by omega) = d.2.2.1 := by
  subst n
  funext i
  unfold piece
  rw [join_word,show (⟨a+1+i.val,_⟩ : Fin (a+(b+c+1))) =
    Fin.natAdd a (Fin.castAdd c i).succ by ext; simp; omega,
    Fin.append_right,Fin.cons_succ,Fin.append_left]

end FccHP.Power
