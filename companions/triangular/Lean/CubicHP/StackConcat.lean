module

public import CubicHP.StackWalkBack

/-! Concatenate an entire record table to one tape and tabulate an assignment in its original order. -/
@[expose] public section
namespace CubicHP.Machine.Stack

open NPComplete.CookLevin Clause
variable {U R : Type} {k : U → R} {x : U → Tape}

theorem flat_le (l : List Tape) : l.flatten.length ≤ (records l).length := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    rw [List.flatten_cons,List.length_append,records,pairBits_length]
    omega

theorem Table.joined {l : U → List Tape} (h : Table k x l) :
    Fast k x (fun u => (l u).flatten) := by
  let n := fun u => (l u).length
  let s := fun u i => ((l u).take i).flatten
  have b : RangeBound k x n s := by
    intro r
    obtain ⟨P,e⟩ := h.data.size r
    refine ⟨P,fun u key i _ => ?_⟩
    apply le_trans _ ((flat_le _).trans (e u key))
    have eq := List.flatten_append (L₁ := (l u).take i) (L₂ := (l u).drop i)
    rw [List.take_append_drop] at eq
    rw [eq,List.length_append]
    exact Nat.le_add_right ..
  have a : Advance k x n s := by
    have t := Table.trans (Advance.source k x n s) (h.pull Sigma.fst)
    apply ((Advance.state k x n s).append (t.read (Advance.index k x n s))).congr
    intro v
    dsimp only [s]
    rw [List.take_add_one,List.flatten_append]
    cases (l v.1)[v.2.val]? <;> simp
  apply (Fast.fold (a := s) h.len (Fast.const k x []) b a).congr
  intro u
  simp [s]

theorem Fast.assignment {n : U → ℕ} {y : ∀ u, Assignment (n u)} (a : Count k x n)
    (h : ∀ (W : Type) (f : W → U) (z : W → Tape) (j : ∀ w, Fin (n (f w))),
      Fast (fun w => k (f w)) z (fun w => x (f w)) →
      Count (fun w => k (f w)) z (fun w => (j w).val) →
      Selects (fun w => k (f w)) z (fun w => y (f w) (j w))) :
    Fast k x (fun u => binary (List.ofFn (y u))) := by
  have t := Table.ofFn (y := fun u i => [finTwoEquiv (y u i)]) a
    (fun W f z j src idx => (h W f z j src idx).truth finTwoEquiv)
  apply t.joined.congr
  intro u
  have eq (l : List Bit) : (l.map (fun b => [finTwoEquiv b])).flatten = binary l := by
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.map_cons,List.flatten_cons,ih]; rfl
  simpa only [List.map_ofFn,Function.comp_def] using eq (List.ofFn (y u))

end CubicHP.Machine.Stack
