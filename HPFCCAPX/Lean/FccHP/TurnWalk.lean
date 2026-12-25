module

public import FccHP.Subwalk

/-! Reverse a walk on the literal reversed word. -/
@[expose] public section
namespace FccHP.Fold
variable {u v w : Word} {a b c d : Site} {f : Fold u} {g : Fold v} {h : Fold w}

def back (i : Idx u.reverse) : Idx u :=
  ⟨u.length-1-i.val,by have e : u.reverse.length = u.length := List.length_reverse; omega⟩

def forth (i : Idx u) : Idx u.reverse :=
  ⟨u.length-1-i.val,by rw [List.length_reverse]; omega⟩

theorem back_read (i : Idx u.reverse) : u.get (back i) = u.reverse.get i := by
  simp only [List.get_eq_getElem,List.getElem_reverse,back]

theorem back_forth (i : Idx u) : back (forth i) = i := Fin.ext (by dsimp [back,forth]; omega)

theorem reversed (p : f.Pins a b) :
    ∃ g : Fold u.reverse, g.Pins b a ∧ f.Subwalk g ∧ g.Subwalk f := by
  have len (i : Idx u.reverse) : i.val < u.length := by simpa using i.isLt
  have inj : Function.Injective (back (u := u)) := by
    intro i j e
    have eq := congrArg Fin.val e
    have := len i
    have := len j
    exact Fin.ext (by dsimp [back] at eq; omega)
  let g : Fold u.reverse :=
    ⟨fun i => f.pos (back i),fun i => f.lattice _,f.unique.comp inj,
      fun i j e => adj_symm (f.step _ _ (by dsimp [back]; have := len j; omega))⟩
  refine ⟨g,⟨by rw [List.length_reverse]; exact p.1,?_,?_⟩,?_,?_⟩
  · intro i hi
    exact p.2.2 (back i) (by dsimp [back]; have := p.1; omega)
  · intro i hi
    have e : u.reverse.length = u.length := List.length_reverse
    exact p.2.1 (back i) (by dsimp [back]; omega)
  · exact subwalk_of_map forth (fun i => congrArg f.pos (back_forth i))
      (fun i => (back_read _).symm.trans (congrArg u.get (back_forth i)))
      (by intro i j h; simp only [Along,forth] at *; omega)
  · exact subwalk_of_map back (fun _ => rfl) back_read
      (by intro i j h; have := len i; have := len j; simp only [Along,back] at *; omega)

end FccHP.Fold
