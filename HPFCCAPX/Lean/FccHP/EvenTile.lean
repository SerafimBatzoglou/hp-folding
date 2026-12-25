module

public import FccHP.TileEntries
public import Mathlib.Tactic.FinCases

/-! Three graph strands on even markers, or three empty reservations
for a missing triangle. -/
@[expose] public section
namespace FccHP.Stack
open Route Seven Alphabet
variable {bits n p g d : ℕ} {pos : 0 < bits} {u v : ℤ}
  {V : Type} {G : Tripartite V g} {c : Selection g} {F : Family bits p g}
  {L R : Equiv.Perm (Fin g)} {i : Fin g} {a : Fin 3} {b : Fin 7}

abbrev Keys := Finset Grid.Key

theorem Slice.used {xs : List (Tag (period bits))} {I : Keys}
    (h : Slice pos u d n v xs I) : I ≠ ∅ := by
  obtain ⟨f,pins,e,_⟩ := h
  have m : cart (enter pos u d 0 v) ∈ f.occupied :=
    Fold.mem_occupied.mpr ⟨⟨0,pins.1⟩,pins.2.1 _ rfl⟩
  rw [e] at m
  intro eq
  simp [Grid.tiles,eq] at m

structure EvenTile (pos : 0 < bits) (F : Family bits p g) (L R : Equiv.Perm (Fin g))
    (i : Fin g) (u v : ℤ) (on : Bool) (T : Fin 3 → Keys) : Prop where
  each : ∀ a, Scheduled pos p (entry F pos (graphID L R i a)) (T a)
  sep : ∀ a b, a ≠ b → Disjoint (T a) (T b)
  used : on → ∀ a, T a ≠ ∅
  cells : ∀ k, (∃ a, k ∈ T a) ↔ on ∧ Rectangle u v (origin bits p) k

theorem make_even (pos : 0 < bits) (hp : 0 < p) (code : V → Fin p → Bits bits)
    (ok : Aligned G c L R) (i : Fin g) (u v : ℤ) :
    ∃ T, EvenTile pos (G.family code) L R i u v (c i).isSome T := by
  by_cases on : (c i).isSome
  · obtain ⟨I,J,K,l,m,r,x,y,z,cells⟩ := (triangle pos u v hp code (ok i on)).split
    let T : Fin 3 → Keys := fun a => if a = 0 then I else if a = 1 then J else K
    refine ⟨T,?_,?_,?_,?_⟩
    · intro a
      fin_cases a
      · change Scheduled pos p (entry (G.family code) pos (graphID L R i 0)) I
        rw [graph_ab]
        exact .inl ⟨_,_,0,by decide,l⟩
      · change Scheduled pos p (entry (G.family code) pos (graphID L R i 1)) J
        rw [graph_ac]
        exact .inl ⟨_,_,0,by decide,m⟩
      · change Scheduled pos p (entry (G.family code) pos (graphID L R i 2)) K
        rw [graph_bc]
        exact .inl ⟨_,_,0,by decide,r⟩
    · intro a b ne
      fin_cases a <;> fin_cases b <;> first | exact (ne rfl).elim | exact x | exact y | exact z | exact x.symm | exact y.symm | exact z.symm
    · intro _ a
      fin_cases a
      · exact Slice.used l
      · exact Slice.used m
      · exact Slice.used r
    · intro k
      simp only [on,true_and,← cells,Finset.mem_union,Finset.mem_union]
      constructor
      · rintro ⟨a,h⟩
        fin_cases a
        · exact .inl (.inl h)
        · exact .inl (.inr h)
        · exact .inr h
      · rintro ((h|h)|h)
        · exact ⟨0,h⟩
        · exact ⟨1,h⟩
        · exact ⟨2,h⟩
  refine ⟨fun _ => ∅,fun a => .inr ⟨rfl,entry_long _ _ hp _⟩,?_,?_,?_⟩ <;> simp [on]

end FccHP.Stack
