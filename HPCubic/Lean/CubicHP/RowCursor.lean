module

public import CubicHP.RowDP

/-! Compute any traceback record by a bounded cursor scan. The terminal
record has width zero and is distinct from every ordinary move. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval.Opt
open Cost CubicHP.Machine.Stack

def cursor (l h : Bool) (s : Stream) : ℕ → ℕ
  | 0 => 0
  | i+1 =>
    let a := cursor l h s i
    a + width l h (s.drop a)

def record (ds : List Move) (i : ℕ) : Move := ds[i]?.getD ⟨0,⟨0,0⟩⟩

theorem cursor_le (l h : Bool) (s : Stream) (i : ℕ) : cursor l h s i ≤ s.length := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have e := width_le l h (s.drop (cursor l h s i))
    rw [List.length_drop] at e
    rw [cursor]
    omega

theorem cursor_shift (l h : Bool) (s : Stream) (i : ℕ) :
    cursor l h s (i+1) = width l h s + cursor l h (rest l h s) i := by
  induction i with
  | zero => simp [cursor]
  | succ i ih =>
    rw [cursor,ih,cursor.eq_2 l h (rest l h s) i]
    simp only [rest,List.drop_drop,Nat.add_assoc]

theorem first_nil (l h : Bool) : first l h [] = ⟨0,⟨0,0⟩⟩ := by
  rcases best_legal l h [] with e|⟨p,b,g,_⟩
  · simp [first,width,e]
  · exact (nonempty b g rfl).elim

theorem trace_at (l h : Bool) (s : Stream) (i n : ℕ) (a : s.length ≤ n) :
    record (trace l h n s) i = first l h (s.drop (cursor l h s i)) := by
  induction n generalizing i s with
  | zero =>
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero a)
    simp [trace,record,first_nil]
  | succ n ih =>
    cases s with
    | nil => simp [trace,record,first_nil]
    | cons x xs =>
      cases i with
      | zero => rfl
      | succ i =>
        have e : (rest l h (x::xs)).length ≤ n := by
          rw [rest,List.length_drop,width]
          omega
        rw [cursor_shift, ← List.drop_drop]
        exact ih _ i e

theorem plan_at (l h : Bool) (s : Stream) (i : ℕ) :
    record (plan l h s) i = first l h (s.drop (cursor l h s i)) :=
  trace_at l h s i _ le_rfl

theorem Follows.positive {s : Stream} {ds : List Move} {l h : Bool} (a : Follows l h s ds)
    (i : ℕ) : 0 < (record ds i).width ↔ i < ds.length := by
  induction a generalizing i with
  | nil => simp [record]
  | cons e _ _ ih =>
    cases i with
    | zero => simp [record,List.length_pos_iff,e]
    | succ i => rw [List.length_cons,Nat.succ_lt_succ_iff]; exact ih i

theorem count_records (l h : Bool) (s : Stream) :
    tally (fun i => 0 < (record (plan l h s) i).width) s.length = (plan l h s).length := by
  rw [tally.congr (q := fun i => i < (plan l h s).length)
    (fun i _ => (follows _ _ _).positive i)]
  unfold tally
  refine Eq.trans (congrArg Finset.card ?_) (Finset.card_range _)
  ext i
  simp only [Finset.mem_filter,Finset.mem_range]
  exact and_iff_right_of_imp fun b => lt_of_lt_of_le b (follows _ _ _).size.1

structure PlanInput {U : Type} (x : U → Bits) (ds : U → List Move) : Prop where
  len : Num x (fun u => (ds u).length)
  widths : Access x (fun u i => (record (ds u) i).width)
  tags : Access x (fun u i => (record (ds u) i).pick.tag)
  fees : Access x (fun u i => (record (ds u) i).pick.fee)

variable {U : Type} {x : U → Bits} {s : U → Stream} {n : U → ℕ}
namespace RowInput

theorem cursor_time (a : RowInput x s) (l h : Bool) (b : Num x n) :
    Num x (fun u => cursor l h (s u) (n u)) := by
  let state := fun u i => unary (cursor l h (s u) i)
  apply Fast.fold (a := state) b (Num.lit _ 0)
    (a.len.bound.range fun u i _ => cursor_le l h (s u) i)
  have src := Advance.source (fun _ => ()) x n state
  have cur : Num _ (fun v : Visit n => cursor l h (s v.1) v.2.val) :=
    Advance.state (fun _ => ()) x n state
  exact cur.add (((a.via Sigma.fst src).drop cur).width_time l h)

theorem record_time (a : RowInput x s) (l h : Bool) (b : Num x n) :
    Num x (fun u => (record (plan l h (s u)) (n u)).width) ∧
    Num x (fun u => (record (plan l h (s u)) (n u)).pick.fee) ∧
    Num x (fun u => (record (plan l h (s u)) (n u)).pick.tag) := by
  have r := a.drop (a.cursor_time l h b)
  have w := r.width_time l h
  simp only [plan_at,first]
  exact ⟨w,(r.take w).best_time l h⟩

theorem plan_time (a : RowInput x s) (l h : Bool) :
    PlanInput x (fun u => plan l h (s u)) where
  len := by
    apply (a.len.tallyOf (p := fun u i => 0 < (record (plan l h (s u)) i).width) ?_).congr
    · exact fun _ => count_records _ _ _
    intro V g y j src b
    exact (Num.lit _ 0).lt ((a.via g src).record_time l h b).1
  widths := fun {_} g {_ _} src b => ((a.via g src).record_time l h b).1
  tags := fun {_} g {_ _} src b => ((a.via g src).record_time l h b).2.2
  fees := fun {_} g {_ _} src b => ((a.via g src).record_time l h b).2.1

end RowInput
end CubicHP.Ratio.Frontier.Interval.Opt
