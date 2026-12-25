module

public import FccHP.ClauseSelect
public import FccHP.TorusFamily

/-! A satisfying assignment yields a perfect matching. -/
@[expose] public section
namespace FccHP.Clause
variable {v l B : ℕ} {F : Formula v l} {x y : Occ l} {a : Fin v → Bool}

variable {p : Fin l → Fin 3} {u w : Pair l}

def selected (F : Formula v l) (a : Fin v → Bool) (p : Fin l → Fin 3) :=
  Finset.univ.image (select F a p)

theorem selected_matching (h : Hits F a p) : Torus.Matching (scheme F) (selected F a p) := by
  intro d i hi j hj e
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hj
  exact congrArg _ (select_inj h d e)

theorem selected_size (h : Hits F a p) : (selected F a p).card = 6*l := by
  have inj : Function.Injective (select F a p) := by
    intro u w e
    exact select_inj h 0 (congrArg (fun i => scheme F i 0) e)
  rw [selected,Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_congr (pair l),
    Fintype.card_fin]

def witness (F : Formula v l) (a : Fin v → Bool) (k : Fin l) : Fin 3 :=
  if a (F.name (k,0)) = F.sign (k,0) then 0 else
  if a (F.name (k,1)) = F.sign (k,1) then 1 else 2

theorem witness_hits (g : ∀ k, Good F a k) : Hits F a (witness F a) := by
  intro k
  obtain ⟨d,e⟩ := g k
  unfold witness
  split
  · assumption
  split
  · assumption
  rcases three d with rfl | rfl | rfl <;> first | assumption | contradiction

theorem perfect (h : Satisfiable F) : Torus.solvable (scheme F) := by
  obtain ⟨a,g⟩ := h
  exact ⟨selected F a (witness F a),selected_matching (witness_hits g),selected_size (witness_hits g)⟩

end FccHP.Clause
