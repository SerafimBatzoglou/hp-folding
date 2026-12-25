module
public import TriAPX.CircuitGap

/-! Put all the amplified threshold circuits in one word. For each
level through a satisfiable prefix, recover a genuine passing input. -/
@[expose] public section
namespace TriAPX.Source.Family
open Ternary CubicHP.Amplify CubicHP.BinarySource CubicHP.Threshold

variable {t n : ℕ} (p : 0 < t) (C : Fin t → CubicHP.Amplify.Circuit (bits n))

def batch : Batch t where
  pos := p
  v i := Rows.vars (stage (instanceAt C i)).out
  m i := Rows.count (stage (instanceAt C i)).out
  F i := clauses (instanceAt C i)
  live i := Ternary.live (instanceAt C i)
  sorted i := Ternary.order (instanceAt C i)

def target := gap.batchWord (batch p C)

def answer (f : Fold (target p C)) (j : Fin t)
    (c : Fin ((gap.weights t).copies (batch p C).m j)) : Candidate :=
  let a := gap.candidate (batch p C) f j c
  CubicHP.BinarySource.extract n ((C j).compile.values (restore (instanceAt C j) a))

def choices (f : Fold (target p C)) :=
  (List.ofFn fun j => List.ofFn (answer p C f j)).flatten

theorem present (f : Fold (target p C)) (j : Fin t)
    (c : Fin ((gap.weights t).copies (batch p C).m j)) :
    answer p C f j c ∈ choices p C f :=
  List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,List.mem_ofFn.mpr ⟨c,rfl⟩⟩

variable (I : CubicHP.Threshold.Instance Candidate) {u v : ℕ} (short : Bounded I n) (correct : Represents C I u v)

include short correct in
theorem found (f : Fold (target p C)) (near : Approx f 1 (gap.weights t).denom)
    (j : Fin t) (yes : ∀ i ≤ j, ∃ x, I.test u v i.val x = true) :
    ∃ x ∈ choices p C f, I.test u v j.val x = true := by
  have sat : ∀ i, i ≤ j → ∃ a, failures ((batch p C).F i) a = ∅ :=
    fun i h => Ternary.complete (instanceAt C i) (satisfiable C I short correct i (yes i h))
  obtain ⟨c,e⟩ := gap.good (batch p C) (fun i => degree (instanceAt C i)) f near j sat
  have h := recover (instanceAt C j) (gap.candidate (batch p C) f j c) e
  exact ⟨_,present p C f j c,(correct j _).symm.trans ((C j).sound _ h)⟩

def solution (f : Fold (target p C)) := I.select (choices p C f)

include short correct in
theorem conversion {R : ℕ} (seed : I.ratio R 1 I.seed) (pos : 0 < v) (lt : v < u)
    (many : tests R v ≤ t) (f : Fold (target p C)) (near : Approx f 1 (gap.weights t).denom) :
    I.ratio u v (solution p C I f) := by
  obtain ⟨j,yes,ok⟩ := Instance.last_exists pos lt.le seed p (enough pos lt many)
  obtain ⟨x,m,b⟩ := found p C I short correct f near j yes
  exact ok _ (I.selects seed.1 m b)

end TriAPX.Source.Family
