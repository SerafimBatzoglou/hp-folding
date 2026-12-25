module

public import SquareHP.ReadLink

/-! The whole list of top objects lies on the original clock in
    word order, regardless of its physical permutation. -/
@[expose] public section
namespace SquareHP.Rails.Instance.Assignment.VisitList
open Draw
variable {A : Instance} {P : A.Assignment} {c : Costs} (V : P.VisitList c) {i j : ℕ}

theorem across_visit (m : i ∈ A.objects) (n : j ∈ A.objects) :
    Apart (V.L i) (P.exitSites j) := by
  by_cases e : i = j
  · subst j
    exact (V.paths i m).parts.apart
  exact P.diff_visit m n e (V.arrival_visit m) (P.exit_visit n)

theorem left_link (w : j ∈ A.objects) (m : i ∈ A.objects) (n : i+1 ∈ A.objects)
    (b : j ≠ i+1) : Apart (V.L j) (V.link i) := by
  intro r u t v p x y
  rcases y with (y|y)|y
  · exact V.across_visit w m r u t v p x y
  · exact b (V.h_left m n w v u y x).1
  exact P.diff_visit w n b (V.arrival_visit w) (V.arrival_visit n) r u t v p x y

theorem right_link (w : j ∈ A.objects) (m : i ∈ A.objects) (n : i+1 ∈ A.objects)
    (a : j ≠ i) : Apart (P.exitSites j) (V.link i) := by
  intro r u t v p x y
  rcases y with (y|y)|y
  · exact P.diff_visit w m a (P.exit_visit w) (P.exit_visit m) r u t v p x y
  · exact a (V.h_right m n w v u y x).1
  exact V.across_visit n w t v r u p y x

theorem link_apart (m : i ∈ A.objects) (n : i+1 ∈ A.objects)
    (w : j ∈ A.objects) (g : j+1 ∈ A.objects) (ne : i ≠ j) :
    Apart (V.link i) (V.link j) := by
  intro r u t v p x y
  rcases x with (x|x)|x
  · exact V.right_link m w g ne r u t v p x y
  · rcases y with (y|y)|y
    · exact ne (V.h_right m n w u v x y).1.symm
    · exact ne (V.shuttles.exclusive i m n j w g r u t v p x y).1
    exact ne (Nat.succ.inj (V.h_left m n g u v x y).1.symm)
  exact V.left_link n w g (by omega) r u t v p x y

theorem series :
    Series (A.plan.timer 10) P.sacrificed A.s.m A.lastObj A.markIn A.endAt
      P.startPort P.endPort V.C V.link := by
  have mem {i : ℕ} (l : A.s.m ≤ i) (h : i ≤ A.lastObj) := A.object_range.mpr ⟨l,h⟩
  refine ⟨fun r _ => (A.plan.timer_mono 10 r).monotone,
    fun _ l h => V.read (mem l h),?_,?_,?_,?_,?_,?_⟩
  · exact fun i l h => V.read_link (mem l h.le) (mem (by omega) h)
  · exact fun i l h => V.link_start (mem l h.le) (mem (by omega) h)
  · exact fun i l h => V.link_end (mem l h.le) (mem (by omega) h)
  · intro i j l w h
    have a := mem l (w.le.trans h)
    have b := mem (l.trans w.le) h
    exact P.diff_visit a b w.ne (V.core_visit a) (V.core_visit b)
  · intro i j l w h
    exact V.link_apart (mem l (by omega)) (mem (by omega) (by omega))
      (mem (by omega) h.le) (mem (by omega) h) w.ne
  exact fun i j l h u t => V.other_link (mem l h) (mem u t.le) (mem (by omega) t)

theorem assembled :
    ∃ R, Spelled (A.plan.timer 10) P.sacrificed (A.markIn A.s.m) (A.endAt A.lastObj)
      (P.startPort A.s.m) (P.endPort A.lastObj) R ∧
      withinSeries A.s.m A.lastObj V.C V.link R :=
  V.series.assemble (A.object_range.mp A.first_object).2 le_rfl

end SquareHP.Rails.Instance.Assignment.VisitList
