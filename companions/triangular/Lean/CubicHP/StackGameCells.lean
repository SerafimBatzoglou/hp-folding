module

public import CubicHP.StackGameIndex

/-! All ten actual lookups, including the relation-dependent sixth cell. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Games

open Amplify LongCode
variable {U R B : Type} {k : U → R} {x : U → Tape}
  {V I : U → Type} {v : ∀ u, Numbering (V u)} {i : ∀ u, Numbering (I u)}
  {G : ∀ u, Game (V u) (I u) B} {e : ∀ u, I u}

theorem Edge.locate (b : Numbering B) (a : Edge k x v G e)
    (n : Count k x (fun u => (v u).n)) (j : Count k x (atIndex i e))
    (s : Seed B) (d : Fin 10) :
    Count k x (fun u => ((Game.cells (v u) (i u) b).idx ((G u).address (e u) s d)).val) := by
  obtain ⟨f,g,h,p⟩ := s
  have edge := right b (v := v) n j
  fin_cases d
  · exact edge f
  · exact edge g
  · exact edge (f+g)
  · exact edge h
  · exact edge (h+f*g)
  · exact a.rel (fun u w => unary ((Game.cells (v u) (i u) b).idx
      (.inr (e u,h+w))).val) (fun w => edge (h+w))
  · exact edge (h + p ∘ Prod.fst)
  · exact edge (h + p ∘ Prod.snd)
  · exact left i b a.src p
  · exact left i b a.dst p

theorem accesses (b : Numbering B)
    (n : Count k x (fun u => (v u).n)) (j : ∀ u, Fin (Game.rows (i u) b).n)
    (idx : Count k x (fun u => (j u).val))
    (a : Edge k x v G (fun u => ((Game.rows (i u) b).idx.symm (j u)).1)) :
    Literals.Access k x (fun u => (G u).tests (v u) (i u) b) j := by
  obtain ⟨e,s⟩ := split (i := i) b j idx
  refine ⟨fun d => ?_,fun w => Fast.const _ _ [Game.judge (Numbering.bit.idx.symm ∘ w)]⟩
  exact s (fun u z => unary ((Game.cells (v u) (i u) b).idx
    ((G u).address ((Game.rows (i u) b).idx.symm (j u)).1 z d)).val)
    (fun z => a.locate b n e z d)

end CubicHP.Machine.Stack.Games
