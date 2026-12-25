module

public import CubicHP.RunView

/-! The four streams depend on the original retained list alone.
The mixed meeting selects witnesses for these fixed streams. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Run
noncomputable section

def Start (w : Word) (rev : Bool) (d : ℕ) : List ℕ → Prop
  | [] => True
  | k::_ => flag w rev k d

def seed (w : Word) (rev : Bool) : List ℕ → ℕ
  | [] => 2
  | k::_ => (face w rev k).enter.toNat + 2

def make (w : Word) (r : ℕ) : Segment :=
  let rev := direction w r
  let ks := visit w r
  ⟨rev,seed w rev ks,runs w rev ks⟩

variable {w : Word} {r : ℕ} {rev : Bool} {ks : List ℕ} {d : ℕ}

theorem start_seed (w : Word) (rev : Bool) (ks : List ℕ) :
    Start w rev (seed w rev ks) ks := by
  cases ks with
  | nil => trivial
  | cons k _ =>
    simp only [Start,seed,flag]
    have : (face w rev k).enter.toNat ≤ 1 := by cases (face w rev k).enter <;> decide
    exact ⟨by omega,fun a => by omega⟩

theorem follow (m : ∀ k ∈ ks, k ∈ group w r)
    (f : ∀ k ∈ ks, aligned w rev k) (c : ks.IsChain (link w rev))
    (a : Start w rev d ks) :
    Sequence w rev d ks (runs w rev ks) ∧
    ∀ i j, view (streams d (runs w rev ks)) rev i j =
      (order (decide (rev ≠ j)) ks).flatMap (letters w i j) := by
  induction ks generalizing d with
  | nil =>
    refine ⟨.nil d,fun i j => ?_⟩
    cases rev <;> cases i <;> cases j <;> simp [runs,streams,view,order]
  | cons k ks ih =>
    have b := m k List.mem_cons_self
    have mt : ∀ t ∈ ks, t ∈ group w r := fun t h => m t (List.mem_cons_of_mem _ h)
    have ft : ∀ t ∈ ks, aligned w rev t := fun t h => f t (List.mem_cons_of_mem _ h)
    have h : Start w rev (next (face w rev k).pair) ks := by
      cases ks with
      | nil => trivial
      | cons t ts => exact advance b (mt t List.mem_cons_self) (List.isChain_cons_cons.mp c).1
    have z : flag w rev k d := a
    obtain ⟨e,u⟩ := ih mt ft c.tail h
    refine ⟨.cons (accept (member b) (f k List.mem_cons_self) z) e,fun i j => ?_⟩
    change view (streams d ((face w rev k).pair :: runs w rev ks)) rev i j = _
    rw [streams,view_cat,view_pair z,u,order_cons]
    by_cases y : rev = j <;> simp [y]

theorem line_eq (s : Segment) (i j : Bool) :
    s.line i j = view (streams s.hist s.runs) s.rev i j := rfl

theorem made (w : Word) (r : ℕ) :
    (make w r).ReadsGroup w r ∧ ∀ i j, (make w r).line i j =
      (order j (sorted (group w r))).flatMap (letters w i j) := by
  obtain ⟨a,b⟩ := follow (r := r) (fun _ h => mem_visit.mp h)
    (fun _ h => along (mem_visit.mp h)) (visit_chain w r)
    (start_seed w (direction w r) (visit w r))
  refine ⟨⟨visit w r,visit_perm w r,a⟩,fun i j => ?_⟩
  have t := b i j
  rw [visit,order_twice] at t
  rw [line_eq]
  simp only [make,visit]
  exact t

theorem placed (w : Word) (i j : Bool) :
    Placed i j [make w 0,make w 1,make w 2] (lines w i j) := by
  unfold lines
  rw [join]
  cases j
  · have u := Fit.cons (i := i) (j := false) [] (make w 0)
      (.cons [] (make w 1) (.cons [] (make w 2) (.nil [])))
    refine ⟨_,List.Perm.refl _,?_⟩
    simpa only [(made w 0).2,(made w 1).2,(made w 2).2,order,Bool.false_eq_true,↓reduceIte,
      List.nil_append,List.append_nil,List.flatMap_append] using u
  have u := Fit.cons (i := i) (j := true) [] (make w 2)
    (.cons [] (make w 1) (.cons [] (make w 0) (.nil [])))
  refine ⟨_,(List.reverse_perm _).symm,?_⟩
  simpa only [(made w 0).2,(made w 1).2,(made w 2).2,order,↓reduceIte,List.reverse_append,
    List.reverse_cons,List.reverse_nil,List.cons_append,List.nil_append,List.append_nil,List.flatMap_append,List.append_assoc] using u

theorem readings (w : Word) : Readings w (lines w) :=
  ⟨make w,fun r _ => (made w r).1,placed w⟩

end
end CubicHP.Ratio.Frontier.Run
