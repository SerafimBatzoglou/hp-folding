module

public import CubicHP.StackSupplyFeed

/-! Compile every physical width of an AC strand by a bounded reverse fold. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Weave

open NPComplete.CookLevin Slices Spell
variable {U R : Type} {k : U → R} {x : U → Tape} {d : U → Plan}

theorem supplyRows {l : U → List Gate}
    (h : logical k x l) (a : ∀ u, ∀ i ∈ l u, i.width = 0 ∨ i.width = 2) :
    Series k x (fun u => supplyAux [] (l u)) := by
  let n := fun u => (l u).length
  let s := fun u i => (scan ((l u).drop i)).bits
  have len : Count k x n := Table.rows h
  have init : Fast k x (fun u => s u (n u)) :=
    (Fast.const k x (scan []).bits).congr fun u => by simp [n,s]
  have bound : RangeBound k x n s := by
    intro r
    obtain ⟨P,e⟩ := (((Count.const k x 21).mul len).add (.const k x 4)).bound r
    refine ⟨P,fun u key i _ => ?_⟩
    apply le_trans _ (e u key)
    exact (space _ (fun j m => a u j (List.mem_of_mem_drop m))).trans
      (by simp only [List.length_drop,n]; omega)
  have step : Retreat k x n s := by
    let f := fun z : Earlier n => z.1
    let j := fun z : Earlier n => z.2.val
    have v := Fast.refl (fun z : Earlier n => k z.1)
      (fun z => pairBits (x z.1) (pairBits (unary z.2.val) (s z.1 (z.2.val+1))))
    have row := (Table.trans v.first (Table.pull h f)).row (n := j) v.second.first
      (fun z => z.2.isLt)
    apply (feed (U := Earlier n) (s := fun z => scan ((l z.1).drop (z.2.val+1)))
      (a := fun z => (l z.1)[z.2.val]'z.2.isLt) v.second.second row).congr
    intro z
    dsimp only [s]
    rw [List.drop_eq_getElem_cons (show z.2.val < (l z.1).length from z.2.isLt),scan]
  have z := Fast.reverseFold (s := s) len init bound step
  have endState : Fast k x (fun u => (scan (l u)).bits) := by simpa only [s,List.drop_zero] using z
  apply Table.congr (finish (s := fun u => scan (l u)) endState)
  intro u
  exact congrArg (List.map unary) (finish_eq _)

end CubicHP.Machine.Stack.Weave
