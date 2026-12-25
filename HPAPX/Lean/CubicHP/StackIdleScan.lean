module

public import CubicHP.StackWordCompiler

/-! Count the initial miss run of any logical plan by a suffix recurrence. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Weave

open NPComplete.CookLevin Slices Spell
variable {U R : Type} {k : U → R} {x : U → Tape} {d : U → Plan}

open Letter Walks
variable {g m : U → ℕ} {l : U → List Strand} {s : U → Strand} {n : U → ℕ}

def misses (v : List Gate) := (v.takeWhile idleGate).length

theorem missesFast {v : U → List Gate} (h : logical k x v) :
    Count k x (fun u => misses (v u)) := by
  let n := fun u => (v u).length
  let r := fun u i => misses ((v u).drop i)
  let s := fun u i => unary (r u i)
  have len : Count k x n := Table.rows h
  have init : Fast k x (fun u => s u (n u)) :=
    (Fast.const k x (unary 0)).congr fun u => by simp [s,r,n,misses]
  have bound : RangeBound k x n s := by
    intro q
    obtain ⟨P,e⟩ := len.bound q
    refine ⟨P,fun u key i _ => ?_⟩
    simp only [s,unary_length,r,misses]
    apply le_trans _ (e u key)
    have le (w : List Gate) : (w.takeWhile idleGate).length ≤ w.length := by
      induction w with
      | nil => simp
      | cons a w ih =>
        rw [List.takeWhile_cons]
        split <;> simp [ih]
    exact (le _).trans (by simp [n])
  have step : Retreat k x n s := by
    let f := fun z : Earlier n => z.1
    let j := fun z : Earlier n => z.2.val
    have p := Fast.refl (fun z : Earlier n => k z.1)
      (fun z => pairBits (x z.1) (pairBits (unary z.2.val) (s z.1 (z.2.val+1))))
    have row := (Table.trans p.first (Table.pull h f)).row (n := j) p.second.first
      (fun z => z.2.isLt)
    have cur : Count _ _ (fun z : Earlier n => r z.1 (z.2.val+1)) := p.second.second
    apply (row.first.guard (.const _ _ (unary 0)) cur.succ).congr
    intro z
    have lt : z.2.val < (v z.1).length := z.2.isLt
    dsimp only [s,r,misses,f,j]
    rw [List.drop_eq_getElem_cons lt,List.takeWhile_cons]
    cases e : (v z.1)[z.2.val].hit <;> simp [idleGate,e]
  exact Fast.reverseFold (s := s) len init bound step

end CubicHP.Machine.Stack.Weave
