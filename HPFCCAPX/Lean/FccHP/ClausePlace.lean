module

public import FccHP.ClauseDegree

/-! Use a transposition to send the special slot to a true literal.
Each Boolean variable consumes exactly its opposite alternatives. -/
@[expose] public section
namespace FccHP.Clause
variable {v l B : ℕ} {F : Formula v l} {x y : Occ l} {a : Fin v → Bool}

variable {p : Fin l → Fin 3} {u w : Pair l}

def place (p : Fin l → Fin 3) (x : Occ l) : Occ l := (x.1, Equiv.swap 0 (p x.1) x.2)

theorem place_inj (p : Fin l → Fin 3) : Function.Injective (place p) := by
  rintro ⟨k,d⟩ ⟨j,e⟩ h
  obtain rfl : k = j := congrArg Prod.fst h
  have t := (Equiv.swap 0 (p k)).injective (show Equiv.swap 0 (p k) d = Equiv.swap 0 (p k) e from
    congrArg Prod.snd h)
  rw [t]

def serve (F : Formula v l) (a : Fin v → Bool) (p : Fin l → Fin 3) (x : Occ l) :=
  let y := place p x
  if x.2 = 0 then special y else fill y (decide (x.2 = 1)) (a (F.name y))

def select (F : Formula v l) (a : Fin v → Bool) (p : Fin l → Fin 3) : Pair l → Fin (21*l)
  | .inl x => choice x (a (F.name x))
  | .inr x => serve F a p x

theorem serve_pair {d : Fin 3} (h : d = 0 ∨ d = 1) (F : Formula v l) (a : Fin v → Bool)
    (p : Fin l → Fin 3) (x : Occ l) :
    scheme F (serve F a p x) d = pair l (.inr x) := by
  obtain ⟨k,t⟩ := x
  have table := pair_table h F
  rcases three t with rfl | rfl | rfl
  · exact (table _).2.2.1
  · exact (table _).2.2.2 true _
  exact (table _).2.2.2 false _

def Hits (F : Formula v l) (a : Fin v → Bool) (p : Fin l → Fin 3) :=
  ∀ k, a (F.name (k,p k)) = F.sign (k,p k)

theorem serve_alt (h : Hits F a p) (x : Occ l) :
    scheme F (serve F a p x) 2 = alt l (place p x,a (F.name (place p x))) := by
  unfold serve
  dsimp only
  split
  · rw [special_2]
    obtain ⟨k,t⟩ := x
    rename_i e
    obtain rfl : t = 0 := e
    simp [place,h k]
  exact fill_2 _ _ _ _

end FccHP.Clause
