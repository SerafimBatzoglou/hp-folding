module

public import CubicHP.StackCascadeFold

/-! Reduce the full coded reduction to one uniform local tower-symbol computation. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Coding

open NPComplete.CookLevin CubicHP.Code Ratios
variable {U : Type} {k : U → Factor} {x : U → Tape} {g i j : U → ℕ} {B : ℕ}

variable {d : U → Graphs.Data} {e : ∀ u, Fin (d u).n}

theorem name (h : SymbolProgram B) (t : Fast k x (fun u => request (k u)))
    (a : Graphs.Emits k x d) (b : Count k x (fun u => (e u).val))
    (p : ∀ u, Fin (packets (radius B (k u)) (d u).n))
    (c : Count k x (fun u => (p u).val)) (s : Option Side) (v : Bool) :
    Fast k x (fun u => List.ofFn
      ((d u).edges.names (Coded.labels B (k u)) ((d u).edges.endpoint s (e u) v) (p u))) := by
  have init := root a (e := e) b s v (parameter B t)
  apply (expand h t a.len c (fun u =>
    (d u).edges.label (radius B (k u)) ((d u).edges.endpoint s (e u) v)) init).congr
  intro u
  exact congrArg List.ofFn (name_eq _ _ _ _).symm

theorem tags (h : SymbolProgram B) : Coded.TagProgram B := by
  have y := Fast.refl Prod.fst (given Graphs.encode)
  refine ⟨y.second,(dimensions B).1,(dimensions B).2,?_⟩
  intro W f z p q s v src idx bit
  have req := src.trans (y.first.pull f)
  have a : Graphs.Emits _ _ (fun w => (f w).2) := src.trans (y.second.pull f)
  have u := name h req a (e := fun w => (p w).1)
    idx.edge (fun w => (p w).2) idx.packet s v
  apply ((u.discard bit).inspect (fun o => o.getD false)).congr
  intro w
  rw [List.head?_drop,List.getElem?_ofFn]
  split
  · rfl
  · rename_i bad
    exact (bad (q w).isLt).elim

theorem of_symbols (h : ∀ B, SymbolProgram B) : APXHard :=
  Coded.of_tags fun B => tags (h B)

end CubicHP.Machine.Stack.Coding
