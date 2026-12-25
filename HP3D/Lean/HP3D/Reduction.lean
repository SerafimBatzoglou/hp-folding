module

public import HP3D.Large

/-! End-to-end reduction. Each input of this theorem remains an explicit
mathematical or complexity obligation until independently discharged. -/
@[expose] public section
namespace HP3D
open FccHP NPComplete.CookLevin

structure Candidate (w : Word) (b : ℕ) (p : Path) : Prop where
  span : p.length = w.length
  route : Route p
  short : Short b p

/-- Fixed H count, unbounded total length. The small branch has free ends. -/
def BoundedTurns : Prop :=
  ∀ H, ∃ b, ∀ w : Word, (hs w).card < H →
    ∃ p, Candidate w b p ∧ optimum w ≤ hits w p

def Maximizes (b : ℕ) (pick : Word → Path) :=
  ∀ w, Candidate w b (pick w) ∧
    ∀ p, Candidate w b p → hits w p ≤ hits w (pick w)

def combined (m : ℕ) (best : Gaps → Path) (pick : Word → Path) (w : Word) :=
  if threshold m ≤ (hs w).card then paddedWord m best w else pick w

/-- Computation only. Both searches have fixed budgets for the number of
straight segments. Neither search is required to approximate the optimum here. -/
def SearchTime : Prop :=
  ∀ k m b : ℕ, 0 < m → 0 < b →
    ∃ best pick, Selects k m best ∧ Maximizes b pick ∧
    Nonempty (TM0ComputableInPolyTime letters id
      (fun w => (combined m best pick w).tail.flatMap encode))

/-- Local comparison to be obtained from the scored constructions. -/
def Homogeneous : Prop :=
  ∃ (J : Type) (F : Family J) (k q base : ℕ) (ε : ℝ),
    Finite J ∧ 0 < q ∧ 0 < base ∧ 0 < ε ∧ LocalEstimate F k q base ε

theorem homogeneous_fixed (localBound : Homogeneous) : ∃ k m, FixedBlock k m := by
  obtain ⟨J,F,k,q,b,e,f,hq,hb,he,h⟩ := localBound
  let _inst : Fintype J := Fintype.ofFinite J
  exact ⟨k,fixed_block F k hq hb he h⟩

theorem timed_of_paths (paths : Word → Path)
    (time : Nonempty (TM0ComputableInPolyTime letters id
      (fun w => (paths w).tail.flatMap encode)))
    (correct : ∀ w, Achieves w (paths w)) : ThreeQuarters := by
  let f (w : Word) := (correct w).2.1.walk (correct w).1
  refine ⟨f,?_,fun w g => (correct w).2.2 g⟩
  have same : (fun w => output (f w)) = (fun w => (paths w).tail.flatMap encode) :=
    funext fun w => (correct w).2.1.walk_bits (correct w).1
  rw [Timed, same]
  exact time

theorem reduction (upper : Halo) (localBound : Homogeneous)
    (small : BoundedTurns) (cost : SearchTime) : ThreeQuarters := by
  obtain ⟨k,m,fix⟩ := homogeneous_fixed localBound
  obtain ⟨b,exactSmall⟩ := small (threshold m)
  obtain ⟨best,pick,sel,ok,t⟩ := cost k m (b+1) fix.1 (Nat.succ_pos _)
  apply timed_of_paths (combined m best pick) t
  intro w
  unfold combined
  split
  · rename_i h
    exact padded_achieves upper fix sel w h
  rename_i h
  obtain ⟨p,valid,high⟩ := exactSmall w (lt_of_not_ge h)
  obtain ⟨chosen,beats⟩ := ok w
  have le := beats p ⟨valid.span,valid.route,valid.short.mono (Nat.le_succ b)⟩
  refine ⟨chosen.span, chosen.route, fun other => ?_⟩
  have := other.le_optimum
  omega

end HP3D
