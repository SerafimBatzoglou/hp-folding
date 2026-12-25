module

public import CubicHP.CalendarRank

/-! Two nested sums suffice for a calendar read. Each summand is
evaluated on one parity at a time, avoiding a variable-length sort. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval.Edit
open Bands Opt Cost CubicHP.Machine.Stack
noncomputable section

variable {U : Type} {x : U → Bits} {w : U → Word} {j : U → ℕ}
    {f : U → Event → ℕ} {p : U → Slot}

def EventEval (x : U → Bits) (f : U → Event → ℕ) :=
  ∀ o, SlotEval x (fun u p => f u (o,p))

theorem calendar_fold (a : Input x w) (t v : Index) (q : EventEval x f) :
    Num x (fun u => ((calendar (w u) t v).map (f u)).sum) := by
  have r := row_fold a false t (f := fun u p => f u (false,p)) (q false)
  have s := row_fold a true v (f := fun u p => f u (true,p)) (q true)
  apply (r.add s).congr
  intro u
  rw [((calendar_perm _ _ _).map _).sum_eq,mix,origin,List.map_append,
     List.sum_append,List.map_map,List.map_map]
  rfl

theorem clock_length (a : Input x w) (t v : Index) :
    Num x (fun u => (clock (w u) t v).size) :=
  (list_length a false t).add (list_length a true v)

theorem start_time (a : Input x w) (o b : Bool) (m : Num x j) :
    Num x (fun u => start (w u) o b (j u)) := by
  have k : Num x (fun u => source (w u) b (j u)) :=
    (Test.const _ (b = true)).cond ((a.minorityCount.sub (Num.lit _ 1)).sub m) m
  have d := a.stamp (index_time a o k)
  exact (Test.const _ (b = true)).cond (a.period.sub d) d

theorem slot_time (a : Input x w) (t v : Index) (o : Bool) (m : SlotTime x p) :
    Num x (fun u => time (w u) t v (o,p u)) := by
  let b := (tableFor t v o).2.2
  have d := (start_time a o b m.rank).add ((Num.lit _ 2).mul m.cost)
  exact (Test.const _ (b = true)).cond (a.period.sub d) d

theorem key_time (a : Input x w) (t v : Index) (o : Bool) (m : SlotTime x p) :
    Num x (fun u => key (w u) t v (o,p u)) :=
  ((Num.lit _ 2).mul (slot_time a t v o m)).add (Num.lit _ o.toNat)

theorem earlier_time (a : Input x w) (t v : Index) (o : Bool) (m : SlotTime x p) :
    Num x (fun u => earlierCount (w u) t v (o,p u)) := by
  apply calendar_fold a t v (f := fun u z =>
    if key (w u) t v z < key (w u) t v (o,p u) then 1 else 0)
  intro d V g y q r b
  have l := key_time (a.via g r) t v d b
  have k := (key_time a t v o m).via g r
  exact (l.lt k).cond (Num.lit _ 1) (Num.lit _ 0)

theorem lookup_time (a : Input x w) (t v : Index) (m : Num x j) (q : EventEval x f) :
    Num x (fun u => f u (slot (calendar (w u) t v) (j u))) := by
  let term := fun u z => if earlierCount (w u) t v z = j u then f u z else 0
  have test : EventEval x term := by
    intro o V g y p r b
    have k := earlier_time (a.via g r) t v o b
    exact (k.eq (m.via g r)).cond (q o g r b) (Num.lit _ 0)
  have z := Num.lit x 0
  have missing : Num x (fun u => f u (false,⟨0,0,false,0⟩)) :=
    q false id (Writes.input _) (p := fun _ => ⟨0,0,false,0⟩) ⟨z,z,z,z⟩
  have body := calendar_fold a t v test
  apply ((m.lt (clock_length a t v)).cond body missing).congr
  exact fun u => (lookup_sum _ _ _ _ _).symm

end
end CubicHP.Ratio.Frontier.Interval.Edit
