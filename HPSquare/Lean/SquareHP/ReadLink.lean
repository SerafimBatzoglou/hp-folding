module

public import SquareHP.VisitIsolation

/-! The exit, the whole path between column boundaries and the next
    descent give precisely one original movement in each lane. -/
@[expose] public section
namespace SquareHP.Rails.Instance.Assignment.VisitList
open Draw
variable {A : Instance} {P : A.Assignment} {c : Costs} (V : P.VisitList c) {i j : ℕ}

theorem path (m : i ∈ A.objects) (n : i+1 ∈ A.objects) :
    Bundle (P.endPort i) (P.startPort (i+1)) (fun _ => A.s.J.toNat) (V.link i) := by
  have q := V.paths i m
  have b := V.paths (i+1) n
  have a : Touch (V.H i) (P.exitSites i) (westPort (P.colL i) (A.homeY i)) :=
    fun _ l _ h _ x y => (V.h_right m n m l h x y).2
  have d : Touch (V.H i) (V.L (i+1)) (westPort (P.colR (i+1)) (A.homeY (i+1))) :=
    fun _ l _ h _ x y => (V.h_left m n n l h x y).2
  have k := P.diff_visit m n (Nat.ne_of_lt (Nat.lt_succ_self _))
    (P.exit_visit m) (V.arrival_visit n)
  have u := q.leave.join (V.shuttles.draw i m n) a.symm
  apply (u.join b.enter (d.prepend k)).recost
  intro r t
  have e := b.paid r t
  rw [P.prior_next m] at e
  exact e

theorem read_link (m : i ∈ A.objects) (n : i+1 ∈ A.objects) :
    Spelled (A.plan.timer 10) P.sacrificed (A.endAt i) (A.markIn (i+1))
      (P.endPort i) (P.startPort (i+1)) (V.link i) := by
  rw [A.next_mark]
  exact (V.path m n).spell _ (fun r _ => A.between_time n r) (west_rack _ _) (south_rack _ _)

theorem link_start (m : i ∈ A.objects) (n : i+1 ∈ A.objects) :
    Touch (V.C i) (V.link i) (P.endPort i) := by
  have s := P.diff_visit m n (Nat.ne_of_lt (Nat.lt_succ_self _))
    (V.core_visit m) (V.arrival_visit n)
  exact (((V.paths i m).parts.last.append (V.h_core m n m).symm).append s)

theorem link_end (m : i ∈ A.objects) (n : i+1 ∈ A.objects) :
    Touch (V.link i) (V.C (i+1)) (P.startPort (i+1)) := by
  have s := P.diff_visit m n (Nat.ne_of_lt (Nat.lt_succ_self _))
    (P.exit_visit m) (V.core_visit n)
  apply (V.paths (i+1) n).parts.first.prepend
  intro r u t v p x y
  exact x.elim (fun z => s r u t v p z y) (fun z => V.h_core m n n r u t v p z y)

theorem other_link (w : j ∈ A.objects) (m : i ∈ A.objects) (n : i+1 ∈ A.objects)
    (a : j ≠ i) (b : j ≠ i+1) : Apart (V.C j) (V.link i) := by
  intro r u t v p x y
  rcases y with (y|y)|y
  · exact P.diff_visit w m a (V.core_visit w) (P.exit_visit m) r u t v p x y
  · exact V.h_core m n w t v r u p y x
  exact P.diff_visit w n b (V.core_visit w) (V.arrival_visit n) r u t v p x y

end SquareHP.Rails.Instance.Assignment.VisitList
