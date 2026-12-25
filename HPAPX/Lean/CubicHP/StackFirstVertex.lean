module

public import CubicHP.StackVertexIndex

/-! First-occurrence numbering on a table that can contain arbitrarily many repeated endpoints. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Coding

open Computability NPComplete.CookLevin CubicHP.Code
variable {U R : Type} {k : U → R} {x : U → Tape} {r g i : U → ℕ}

variable {d : U → Graphs.Data} {e : ∀ u, Fin (d u).n}

theorem first {l : U → List Vertex} {v : U → Vertex}
    (h : Table k x (fun u => (l u).map record)) (a : Count k x (fun u => vertex (v u))) :
    Count k x (fun u => (l u).idxOf (v u)) := by
  let n := fun u => (l u).length
  let r := fun u j => ((l u).drop j).idxOf (v u)
  let s := fun u j => unary (r u j)
  have len : Count k x n := h.rows
  have init : Fast k x (fun u => s u (n u)) :=
    (Fast.const k x (unary 0)).congr fun u => by simp [s,r,n]
  have bound : RangeBound k x n s :=
    len.bound.range fun u j _ =>
      List.idxOf_le_length.trans (by simp [n])
  have step : Retreat k x n s := by
    let f := fun z : Earlier n => z.1
    let j := fun z : Earlier n => z.2.val
    have p := Fast.refl (fun z : Earlier n => k z.1)
      (fun z => pairBits (x z.1) (pairBits (unary z.2.val) (s z.1 (z.2.val+1))))
    have row : Count _ _ (fun z : Earlier n => vertex ((l z.1)[z.2.val]'z.2.isLt)) :=
      (Table.trans p.first (h.pull f)).row (n := j) p.second.first (fun z => z.2.isLt)
    have equal := row.eq (p.first.trans (a.pull f))
    have cur : Count _ _ (fun z : Earlier n => r z.1 (z.2.val+1)) := p.second.second
    apply (Count.choose equal (.const _ _ 0) cur.succ).congr
    intro z
    have lt : z.2.val < (l z.1).length := z.2.isLt
    dsimp only [r,f]
    rw [List.drop_eq_getElem_cons lt,List.idxOf_cons]
    simp only [vertex_inj.eq_iff,decide_eq_true_eq,beq_iff_eq]
  exact Fast.reverseFold (s := s) len init bound step

theorem number (a : Graphs.Emits k x d) (b : Count k x (fun u => (e u).val))
    (s : Option Side) (v : Bool) :
    Count k x (fun u => (d u).edges.endpoints.idxOf ((d u).edges.endpoint s (e u) v)) :=
  first (vertices a) (v := fun u => (d u).edges.endpoint s (e u) v)
    (endpoint a (e := e) b s v)

end CubicHP.Machine.Stack.Coding
