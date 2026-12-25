module
public import TriAPX.Station

/-! A private advancing column and its short row refer to the same
column of the insert. Their readouts agree by determinism. -/
@[expose] public section
namespace TriAPX
variable {w : Word} {P : Plan w} {f : Fold w} {D : RoofData f} {C : Chord D.pair}
    {S : Stripe P} {N : Needs w} {R : Transit P.M P.m} {u : ℤ}

theorem Plan.positive (P : Plan w) : 0 < P.M :=
  lt_of_lt_of_le (P.sizes.margin P.scale.minimum).1 P.sizes.order

structure ShortCheck (T : Station S) where
  row : Stripe P
  test : Station row
  same : T.A = test.A
  short : row.Short
  due : test.Due (-1000*P.M)

namespace ShortCheck
variable {T : Station S} (K : ShortCheck T)

def Uses (N : Needs w) := K.row.Uses N ∧ K.test.Uses N

theorem checked (h : P.Scene D) (ok : N.Met P f) (used : K.Uses N)
    {V : Trial R} (obs : T.Observed D V u) : V.checked := by
  obtain ⟨_,a⟩ := K.row.activate h (used.1.intact ok)
  obtain ⟨Z,z⟩ := K.test.observe a ok used.2 (by have := P.positive; omega) K.due
  have t := obs.reading
  rw [K.same,z.reading] at t
  have eq := Option.some.inj t
  exact ⟨_,Z,a.short K.short,z.lead,z.schedule,congrArg Prod.snd eq.symm,congrArg Prod.fst eq.symm⟩

end ShortCheck

/-- One group of 23 advancing columns in the word, with a short row apiece. -/
structure Run (A B : Station S) (p : ℤ) where
  test : Fin 23 → Station S
  check : ∀ i, ShortCheck (test i)
  first : A.Ahead (test 0)
  next : ∀ i j, i.val+1 = j.val → (test i).Ahead (test j)
  last : (test 22).Ahead B
  due : ∀ i, (test i).Due (p+advanceTime P.M i.val)

namespace Run
variable {A B : Station S} {p : ℤ} (G : Run A B p)

def Uses (N : Needs w) := ∀ i, (G.test i).Uses N ∧ (G.check i).Uses N

theorem bridge (a : S.Active (D := D) C) (ok : N.Met P f) (used : G.Uses N)
    (phase : 0 ≤ p ∧ p ≤ 200000*P.M) {V Z : Trial a.journey.row} {v z : ℤ}
    (first : A.Observed D V v) (last : B.Observed D Z z) : Nonempty (Bridge V Z p) := by
  have times (i : Fin 23) : -500000*P.M ≤ p+advanceTime P.M i.val ∧
      p+advanceTime P.M i.val ≤ 500000*P.M := by
    have := P.positive
    unfold advanceTime
    omega
  choose run obs using fun i => (G.test i).observe a ok (used i).1 (times i) (G.due i)
  exact ⟨⟨run,first.ahead (obs 0) G.first,fun i j h => (obs i).ahead (obs j) (G.next i j h),
    (obs 22).ahead last G.last,fun i => (obs i).schedule,
    fun i => (G.check i).checked a.scene ok (used i).2 (obs i)⟩⟩

end Run
end TriAPX
