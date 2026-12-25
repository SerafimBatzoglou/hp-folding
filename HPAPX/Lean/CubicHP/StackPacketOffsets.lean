module

public import CubicHP.StackIdleScan

/-! Compute both adjacent inactive runs and the absolute letter position of a chosen gate. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Weave

open NPComplete.CookLevin Slices Spell
variable {U R : Type} {k : U → R} {x : U → Tape} {d : U → Plan}

open Letter Walks
variable {g m : U → ℕ} {l : U → List Strand} {s : U → Strand} {n : U → ℕ}

theorem visitFast {v : U → List Gate} (h : logical k x v) (b : Count k x n) :
    Count k x (fun u => returnVisit (v u) (n u)) := by
  have left : logical k x (fun u => ((v u).take (n u)).reverse) :=
    ((Table.take h b).reverse).congr fun _ => by rw [List.map_reverse,List.map_take]
  have right : logical k x (fun u => (v u).drop (n u)) :=
    (Table.drop h b).congr fun _ => List.map_drop.symm
  have l := (Count.const _ _ 2).mul (missesFast left)
  have r := (Count.const _ _ 2).mul (missesFast right)
  exact ((((Count.const _ _ 3).mul b).sub l).add r).succ

theorem indexFast {i : U → ℕ} (a : Count k x g) (b : Count k x m)
    (h : Table k x (fun u => (l u).map strand))
    (j : Count k x n) (e : ∀ u, (l u)[n u]? = some (s u)) (q : Count k x i) :
    Count k x (fun u => baseOf (origin (g u) (m u) (l u) (n u) (s u))
      (s u).gates (i u) + 2) := by
  have row : Fast k x (fun u => strand (s u)) := by
    apply (h.read j).congr
    intro u
    rw [List.getElem?_map,e,Option.map_some,Option.getD_some]
  have full : Series k x (fun u => (s u).gates) := row.second
  have r : Series k x (fun u => (s u).gates.take (i u)) :=
    (Table.take full q).congr fun _ => List.map_take.symm
  exact ((originFast a b h j e).add (spanFast r)).add (.const _ _ 2)

end CubicHP.Machine.Stack.Weave
