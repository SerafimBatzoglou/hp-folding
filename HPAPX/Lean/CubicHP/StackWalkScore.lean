module

public import CubicHP.StackWalkAccess

/-! Count every nonconsecutive adjacent HH pair exactly once by increasing indices. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Walks

variable {U R : Type} {k : U → R} {x : U → Tape}

open Direction Clause BinarySource
variable {y : U → Candidate} {i n : U → ℕ}

variable {w : U → Word} {j : ∀ u, Idx (w u)}

open Amplify
variable {f : ∀ u, Fold (w u)}

def contact {s : Word} (t : Fold s) (p q : Idx s) :=
  p ∈ hs s ∧ q ∈ hs s ∧ p.val+1 < q.val ∧ Adj (t.pos p) (t.pos q)

instance {s : Word} (t : Fold s) (p q : Idx s) : Decidable (contact t p q) := by
  unfold contact
  infer_instance

theorem count_eq {s : Word} (t : Fold s) :
    (∑ p, (Finset.univ.filter (contact t p)).card) = t.score := by
  unfold Fold.score
  rw [show hs s = Finset.univ.filter (fun i => i ∈ hs s) by ext; simp,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases a : i ∈ hs s
  · rw [ite_eq_left a]
    apply congrArg Finset.card
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,contact,a]
  · simp [contact,a]

theorem test (a : Fast k x (fun u => letters (w u))) (d : Access k x f)
    {i : ∀ u, Idx (w u)}
    (b : Count k x (fun u => (i u).val)) (c : Count k x (fun u => (j u).val)) :
    Fast k x (fun u => [decide (contact (f u) (i u) (j u))]) := by
  have m := (d.get (j := i) b).adj (d.get (j := j) c)
  apply ((isH (j := i) a b).andBits ((isH (j := j) a c).andBits
    ((b.succ.succ.le c).andBits m))).congr
  intro u
  simp only [List.cons.injEq,and_true]
  apply Bool.eq_iff_iff.mpr
  simp only [contact,Nat.succ_le_iff,Bool.and_eq_true,decide_eq_true_eq]

theorem score (a : Fast k x (fun u => letters (w u))) (d : Access k x f) :
    Count k x (fun u => (f u).score) := by
  have t : Counts k x (fun u i => (Finset.univ.filter (contact (f u) i)).card) := by
    apply Table.ofFn (word_size a)
    intro W g z i src idx
    have l := word_size (w := fun v => w (g v)) (src.trans (a.pull g))
    apply Count.filter (fun v => Numbering.fin (w (g v)).length)
      (fun v => contact (f (g v)) (i v)) l
    intro V h y j base num
    have r := base.trans (src.pull h)
    exact test (f := fun v => f (g (h v))) (i := fun v => i (h v)) (j := j)
      (r.trans (a.pull (g ∘ h))) (d.take (g ∘ h) r) (base.trans (idx.pull h)) num
  exact t.sum.congr fun u => count_eq (f u)

end CubicHP.Machine.Stack.Walks
