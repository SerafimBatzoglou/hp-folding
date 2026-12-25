module

public import SquareFold.TraceRank

/-! Project an aligned row to one token per column. Plain
columns initially keep their center as an order marker even
when the column emits no match or an insertion. -/
@[expose] public section
namespace SquareFold.Alignment

def route (u : Bool) (a b : Column) : Token :=
  match a.partner with
  | none => .inl a.center
  | some y => if supplies u a.rank b.rank then .inl a.center else .inr y

def path (u : Bool) (A B : List Column) := List.zipWith (route u) A B

variable {L : List Token} {B : List Column}

theorem marks_length (h : Balanced L) : (marks L).length = (ys L).length := by
  simp [marks,h.eq]

theorem path_segment (h : Balanced L) (u : Bool) (q : Window B)
    (e : (marks L).length = B.length) :
    ∃ k ≤ (ys L).length, path u (marks L) B = segment L k := by
  obtain ⟨k,l,t⟩ := q.breakpoint u
  have v := marks_length h
  have z := h.eq
  refine ⟨k,by omega,List.ext_getElem ?_ ?_⟩
  · simp only [path,List.length_zipWith,segment,List.length_append,List.length_map,
      List.length_take,List.length_drop]
    omega
  intro i a b
  simp only [path,List.length_zipWith] at a
  have i1 : i < (marks L).length := by omega
  have i2 : i < B.length := by omega
  have i3 : i < (xs L).length := by omega
  have i4 : i < (ys L).length := by omega
  obtain ⟨p,c,r,_⟩ := mark_at i1
  rw [List.getElem?_eq_getElem i3] at c
  rw [List.getElem?_eq_getElem i4] at r
  have d : (((xs L).take k).map (Sum.inl (β := ℤ))).length = k := by
    simp only [List.length_map,List.length_take]; omega
  simp only [path,List.getElem_zipWith,route,← r,p,t i i2,← Option.some.inj c,segment]
  by_cases ik : i < k
  · rw [ite_eq_left ik,List.getElem_append_left (by rw [d]; exact ik),
      List.getElem_map,List.getElem_take]
  rw [ite_eq_right ik,List.getElem_append_right (by rw [d]; omega),
    List.getElem_map,List.getElem_drop]
  simp only [d,Nat.add_sub_of_le (by omega : k ≤ i)]

theorem trace_piece (p : Piece ℤ ℤ) (h : Balanced p.run) (u : Bool)
    (q : Window B) (e : (columns p).length = B.length) :
    Trace (tokens p) (path u (columns p) B) := by
  cases B with
  | nil => simp [columns] at e
  | cons b B =>
    simp only [columns,List.length_cons,Nat.succ.injEq] at e
    obtain ⟨k,l,g⟩ := path_segment h u q.tail e
    change Trace _ (.inl p.plain :: path u (marks p.run) B)
    rw [g]
    exact trace_segment _ h l

end SquareFold.Alignment
