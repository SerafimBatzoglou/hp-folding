module

public import CubicHP.StackFamilyRows

/-! Flatten a variable number of binary tables with an automatic bound on all intermediate prefixes. -/
@[expose] public section
namespace CubicHP.Machine.Stack

open NPComplete.CookLevin Polynomial
variable {U R : Type} {k : U → R} {x : U → Tape}

theorem table_length (l : List Tape) :
    (tableBits l).length = 2*l.length+1+(records l).length := by
  rw [tableBits,pairBits_length,unary_length]

theorem length_join (p q : List Tape) :
    (tableBits (p ++ q)).length+1 = (tableBits p).length+(tableBits q).length := by
  simp only [table_length,List.length_append,records_append]
  omega

theorem flat_bound (l : List (List Tape)) (i : ℕ) :
    (tableBits (l.take i).flatten).length ≤ (tableBits (l.map tableBits)).length := by
  induction l generalizing i with
  | nil => simp [table_length,records]
  | cons p l ih =>
    rw [List.map_cons,table_length (tableBits p :: _),records,pairBits_length]
    cases i with
    | zero => change 1 ≤ _; omega
    | succ i =>
      rw [List.take_succ_cons,List.flatten_cons]
      have b := ih i
      rw [table_length (l.map tableBits)] at b
      have := length_join p (l.take i).flatten
      rw [List.length_cons]
      omega

theorem Table.flatten {l : U → List (List Tape)}
    (h : Table k x (fun u => (l u).map tableBits)) :
    Table k x (fun u => (l u).flatten) := by
  let n := fun u => (l u).length
  let a := fun u i => tableBits (((l u).take i).flatten)
  have c : Count k x n := h.len.congr fun _ => List.length_map _
  have base : Fast k x (fun u => a u 0) := Table.nil k x
  have bound : RangeBound k x n a := by
    intro r
    obtain ⟨P,e⟩ := Fast.size h r
    exact ⟨P,fun u key i _ => (flat_bound _ _).trans (e u key)⟩
  have step : Advance k x n a := by
    let z := fun v : Visit n => argument x a v.1 v.2.val
    have b : Table (tag k n) z (fun v => ((l v.1).take v.2.val).flatten) :=
      Advance.state k x n a
    have j := Advance.index k x n a
    have g := Fast.atStep (s := a) h n
    have t : Table (tag k n) z (fun v => (l v.1).map tableBits) := g
    have next : Table (tag k n) z (fun v => ((l v.1)[v.2.val]?).getD []) := by
      apply ((j.succ.le (c.atStep (s := a) n)).guard (t.read j) (Table.nil _ _)).congr
      intro v
      by_cases e : v.2.val < (l v.1).length <;> simp [n,e]
    apply Fast.congr (b.append next)
    intro v
    dsimp only [a]
    rw [List.take_add_one,List.flatten_append]
    cases (l v.1)[v.2.val]? <;> simp
  apply (Fast.fold c base bound step).congr
  intro u
  simp [a,n]

end CubicHP.Machine.Stack
