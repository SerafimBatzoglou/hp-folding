module

public import CubicHP.StackWordPieces

/-! Emit the complete binary HP instance and recover absolute strand offsets by suffix lengths. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Weave

open NPComplete.CookLevin Slices Spell
variable {U R : Type} {k : U → R} {x : U → Tape} {d : U → Plan}

open Letter Walks
variable {g m : U → ℕ} {l : U → List Strand} {s : U → Strand} {n : U → ℕ}

theorem wordFast (a : Count k x g) (b : Count k x m)
    (h : Table k x (fun u => (l u).map strand)) :
    Fast k x (fun u => letters (Spell.word (g u) (m u) (l u))) := by
  apply (h.rows.pos.guard (pieceTable a b h).joined (.const k x (letters [P]))).congr
  intro u
  cases l u with
  | nil => rfl
  | cons t ts =>
    simp only [List.length_cons,Nat.succ_pos,decide_true,ite_true]
    exact compiled _ _ _ _

theorem Kcount (t : Tags k x d) : Count k x (fun u => K (d u).w) :=
  (Count.const _ _ 4).add ((Count.const _ _ 6).mul t.width)

theorem generate (t : Tags k x d) :
    Fast k x (fun u => letters (d u).word) :=
  wordFast t.graph.len ((Kcount t).mul t.packets) (strands t)

theorem difference (g m : ℕ) (l : List Strand) (n : ℕ) (s : Strand) (e : l[n]? = some s) :
    (Spell.word g m l).length - (Spell.word g m (l.drop n)).length = origin g m l n s := by
  obtain ⟨lt,h⟩ := List.getElem?_eq_some_iff.mp e
  have dec := List.take_append_drop n l
  rw [List.drop_eq_getElem_cons lt,h] at dec
  have z := word_drop g m (l.take n) s (l.drop (n+1))
  rw [dec] at z
  have pos := (at_origin g m e).front
  obtain ⟨v,y⟩ := pos
  have b := congrArg List.length y
  simp only [origin,List.length_drop,List.length_cons] at b
  rw [List.drop_eq_getElem_cons lt,h,Spell.word,← z,List.length_drop,origin]
  omega

theorem originFast (a : Count k x g) (b : Count k x m)
    (h : Table k x (fun u => (l u).map strand))
    (i : Count k x n) (e : ∀ u, (l u)[n u]? = some (s u)) :
    Count k x (fun u => origin (g u) (m u) (l u) (n u) (s u)) := by
  have z : Table k x (fun u => ((l u).drop (n u)).map strand) :=
    (h.drop i).congr fun _ => List.map_drop.symm
  exact ((word_size (wordFast a b h)).sub (word_size (wordFast a b z))).congr
    fun u => difference _ _ _ _ _ (e u)

end CubicHP.Machine.Stack.Weave
