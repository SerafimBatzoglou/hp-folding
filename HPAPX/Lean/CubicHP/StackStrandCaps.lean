module

public import CubicHP.StackThroughRows

/-! Use the next strand to select the exact separator or the final five-letter cap. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Weave

open NPComplete.CookLevin Slices Spell
variable {U R : Type} {k : U → R} {x : U → Tape} {d : U → Plan}

open Letter Walks
variable {g m : U → ℕ} {l : U → List Strand} {s : U → Strand} {n : U → ℕ}

def cap (g m : ℕ) (s : Strand) : Option Strand → Word
  | none => [P,H,H,H,P]
  | some t => [P,H,H,H,P,P] ++ List.replicate (steps g m s t - 4) P

theorem between {t : U → Strand} (a : Count k x g) (b : Count k x m)
    (h : Fast k x (fun u => strand (s u))) (v : Fast k x (fun u => strand (t u))) :
    Fast k x (fun u => letters (cap (g u) (m u) (s u) (some (t u)))) := by
  have color := (Selects.bit h.first).pair (Selects.bit v.first)
  have w : Count k x (fun u => steps (g u) (m u) (s u) (t u)) :=
    ((Count.const _ _ 10000).mul ((a.add b).add (.const _ _ 10))).add
      (color.value fun q => if q.1 = q.2 then 0 else 1)
  have pads := (Fast.map (w.sub (.const k x 4)) (fun _ => false))
  apply ((Fast.const k x (letters [P,H,H,H,P,P])).append pads).congr
  intro u
  rw [cap,join_letters]
  simp only [letters,Direction.bits,binary,unary,List.map_replicate]
  rfl

theorem capFast (a : Count k x g) (b : Count k x m)
    (h : Fast k x (fun u => strand (s u))) (v : Table k x (fun u => (l u).map strand))
    (i : Count k x n) :
    Fast k x (fun u => letters (cap (g u) (m u) (s u) ((l u)[n u]?))) := by
  apply (i.succ.le v.rows).branch
  · let A := {u // decide (n u + 1 ≤ (l u).length) = true}
    have lt (z : A) : n z.val < (l z.val).length := of_decide_eq_true z.property
    have r := (v.pull Subtype.val).row (i.pull Subtype.val) lt
    apply (between (s := fun z : A => s z.val) (t := fun z : A => (l z.val)[n z.val]'(lt z))
      (a.pull Subtype.val) (b.pull Subtype.val) (h.pull Subtype.val) r).congr
    intro z
    rw [List.getElem?_eq_getElem (lt z)]
  · apply (Fast.const _ _ (letters [P,H,H,H,P])).congr
    intro z
    rw [List.getElem?_eq_none (Nat.le_of_not_gt (of_decide_eq_false z.property))]
    rfl

end CubicHP.Machine.Stack.Weave
