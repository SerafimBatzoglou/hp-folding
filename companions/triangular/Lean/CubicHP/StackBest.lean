module

public import CubicHP.StackBetter

/-! Fold over an indexed family of candidates with a polynomially bounded feasible incumbent. -/
@[expose] public section
namespace CubicHP.Machine.Stack

open NPComplete.CookLevin BinarySource

variable {U R : Type} {k : U → R} {x : U → Tape} {T : Task} (A : T.Approximation)
  {i : U → T.Input} {xs : U → List Candidate}

structure Candidates (k : U → R) (x : U → Tape) (xs : U → List Candidate) : Prop where
  count : Count k x (fun u => (xs u).length)
  fetch : ∀ {V : Type} {g : V → U} {z : V → Tape} {j : V → ℕ},
    Fast (k ∘ g) z (x ∘ g) → Count (k ∘ g) z j →
    Fast (k ∘ g) z (fun v => binary (((xs (g v))[j v]?).getD []))

def best (i : T.Input) (xs : List Candidate) (j : ℕ) :=
  (source A i).select (xs.drop (xs.length-j))

theorem best_ok (i : T.Input) (xs : List Candidate) (j : ℕ) :
    T.feasible i.val (best A i xs j) = true :=
  (source A i).feasible_select (A.good i).1 _

theorem best_step (i : T.Input) (xs : List Candidate) (j : ℕ) :
    let w := best A i xs j
    let v := (xs[xs.length-(j+1)]?).getD []
    (if decide (0 < xs.length-j) then
       binary (if (source A i).better v w then v else w) else binary w) =
      binary (best A i xs (j+1)) := by
  dsimp only [best]
  by_cases b : j < xs.length
  · have d : xs.length-(j+1) < xs.length := by omega
    rw [decide_eq_true (show 0 < xs.length - j by omega),ite_eq_left (rfl : true = true),
      List.drop_eq_getElem_cons d,List.getElem?_eq_getElem d,
      show xs.length-(j+1)+1 = xs.length-j by omega]
    rfl
  · simp [show xs.length-j = 0 by omega,show xs.length-(j+1) = 0 by omega]

theorem select_fast (h : Fast k x (fun u => T.enc (i u))) (l : Candidates k x xs) :
    Fast k x (fun u => binary ((source A (i u)).select (xs u))) := by
  let n := fun u => (xs u).length
  let w := fun u j => best A (i u) (xs u) j
  let s := fun u j => binary (w u j)
  have start : Fast k x (fun u => s u 0) := by
    apply (seed A h).congr
    intro u
    simp only [s,w,best,Nat.sub_zero,List.drop_length,Threshold.Instance.select]
    rfl
  have bound : RangeBound k x n s := by
    intro r
    obtain ⟨P,b⟩ := (length_call A h).bound r
    refine ⟨P,fun u e j _ => ?_⟩
    simp only [s,binary_length]
    exact (A.short _ _ (best_ok A (i u) (xs u) j)).trans (b _ e)
  have step : Advance k x n s := by
    let g := fun v : Visit n => v.1
    let j := fun v : Visit n => v.2.val
    have base := Advance.source k x n s
    have a := Advance.index k x n s
    have c := l.count.atStep (s := s) n
    have d := l.fetch (g := g) base (c.sub a.succ)
    have b := pick A (i := i ∘ g) (w := fun v => w (g v) (j v))
      (h.atStep (s := s) n) d (Advance.state k x n s)
      (fun v => best_ok A (i (g v)) _ _)
    exact ((c.sub a).pos.guard b (Advance.state k x n s)).congr fun _ => best_step A _ _ _
  apply (Fast.fold l.count start bound step).congr
  intro u
  simp only [s,w,best,Nat.sub_self,List.drop_zero]

end CubicHP.Machine.Stack
