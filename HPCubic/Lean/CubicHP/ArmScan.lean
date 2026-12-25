module

public import CubicHP.ArmPiece
public import CubicHP.LocalClosed

/-! Replay the actual sequence of surviving decisions on both sides of
the meeting. The low state bit always permits the requested loan. -/
@[expose] public section
namespace CubicHP.Ratio.LocalPlan
noncomputable section
open Suffix Arm Mixed

def amountPaid (p : ℕ → Prop) (t : ℕ → ℕ) (n : ℕ) :=
  Mixed.sum Mixed.Piece.payment (Policy.book (policy p t) p n)

def reconstruct (p : ℕ → Prop) (t : ℕ → ℕ) (n : ℕ) : Tags :=
  run p (fun j xs =>
    let u := incoming p t j
    trim xs (borrowed p j u) ++ fragment p t j u) [] n

variable {p : ℕ → Prop} {t : ℕ → ℕ} {n N : ℕ}

theorem scan_yield (a : Balanced p N) (l : n ≤ N) (t : ℕ → ℕ) :
    Yield 0 (tally p n) (n-tally p n) (Policy.count (policy p t) p n)
      (amountPaid p t n) (reconstruct p t n) ∧
    (state p (Policy.menu (policy p t)) n % 2 = 1 → Free (reconstruct p t n)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases z : n = 0
    · subst n
      simp [amountPaid,Policy.book,Policy.count,run,visit,state,markers,reconstruct,Mixed.sum]
      exact ⟨Ready.nil _,rfl,by simp [Arm.total],by simp [Arm.total]⟩
    let q := policy p t
    let i := prev p n
    let u := incoming p t n
    let b := borrowed p n u
    have m := a.piece (by omega) l
    have r : i < n := m.lt
    have vv : Policy.Valid q p N := Double.valid a (small_valid no_failure a t)
    have d := delta (p := p) r.le
    have y := tally.bound p i
    have y' := tally.bound p n
    have k : Policy.count q p i = u/2 := rfl
    have sz : Policy.count q p i ≤ tally p i :=
      ((scan a (Policy.menu q)).retains (r.le.trans l)).1
    have loan : b ≤ u%2 := loan_size _ _ _
    obtain ⟨old,free⟩ := ih i r (r.le.trans l)
    obtain ⟨cut,cutK,cutP⟩ := old.lend (b := b) sz (by omega)
      (fun h => free (show u%2 = 1 by omega))
    change b ≤ Policy.count q p i at cutK
    obtain ⟨part,give⟩ := fragment_spec m t u
    have eq : reconstruct p t n =
        trim (reconstruct p t i) b ++ fragment p t n u := m.run_eq _ _
    have pay : amountPaid p t n = amountPaid p t i + (q n u).payment := by
      unfold amountPaid
      rw [Policy.append _ m]
      simp only [Mixed.sum,List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,
        List.sum_nil,Nat.add_zero]
      rfl
    have count : Policy.count q p n = Policy.count q p i + (q n u).added :=
      Policy.markers_eq vv m l
    rw [eq]
    constructor
    · have all := cut.append part (by change (u/2-b)%4 = (0+(Policy.count q p i-b))%4; omega)
      change Yield 0 (tally p i-b+(Double.size p n+b))
        (i-tally p i + targets p i n)
        (Policy.count q p i-b+((q n u).added+b))
        (amountPaid p t i+(q n u).payment) _ at all
      have base : Double.size p n = sites p i n := rfl
      rw [show tally p i-b+(Double.size p n+b) = tally p n by omega,
        show i-tally p i+targets p i n = n-tally p n by omega,
        show Policy.count q p i-b+((q n u).added+b) = Policy.count q p n by omega,
        ← pay] at all
      exact all
    · intro bit
      apply Free.prepend
      apply give
      have e := (m.update (Policy.menu q)).2
      change state p (Policy.menu q) n % 2 = (q n u).code % 2 at e
      change state p (Policy.menu q) n % 2 = 1 at bit
      change (q n u).payment = 0
      unfold Decision.code at e
      split at e <;> omega

open Circle

def frontTags (w : Word) : Tags := reconstruct (primary w) (forward w) ((plans w).cut w)
def backTags (w : Word) : Tags := reconstruct (opposite w) (backward w) ((plans w).other w)
def groups (w : Word) := Meeting.groups (frontTags w).length (backTags w).length

theorem front_yield (w : Word) :
    let a := plans w
    let i := a.cut w
    Yield 0 (tally (primary w) i) (i-tally (primary w) i) (a.s w i)
      (Mixed.sum Mixed.Piece.payment (a.first w)) (frontTags w) :=
  (scan_yield (Suffix.left w)
    (by have := (plans w).split w; omega : (plans w).cut w ≤ size w) (forward w)).1

theorem back_yield (w : Word) :
    let a := plans w
    let i := a.other w
    Yield 0 (tally (opposite w) i) (i-tally (opposite w) i) (a.t w i)
      (Mixed.sum Mixed.Piece.payment (a.second w)) (backTags w) :=
  (scan_yield (Suffix.right w)
    (by have := (plans w).split w; omega : (plans w).other w ≤ size w) (backward w)).1

theorem exact_credits (w : Word) :
    3*(minority w + height w ((plans w).cut w)) + (plans w).payment w =
    3*((frontTags w).length+(backTags w).length) +
    2*(Arm.total Tag.net (frontTags w)+Arm.total Tag.net (backTags w)) := by
  have f := front_yield w
  have b := back_yield w
  have := (Circle.cut ((plans w).split w)).1
  have := f.charge
  have := b.charge
  have := f.size
  have := b.size
  unfold Plans.payment
  omega

theorem clip_budget {w : Word} (k : cutoff ≤ minority w) :
    Meeting.Budget (frontTags w).length (backTags w).length
      (Arm.total Tag.need (frontTags w)) (Arm.total Tag.need (backTags w)) := by
  have f := front_yield w
  have b := back_yield w
  have cap := (plans w).capacity w k
  unfold Plans.Capacity at cap
  rw [← f.size,← b.size,((plans w).targets w).1,((plans w).targets w).2] at cap
  have fw := f.witnesses
  have bw := b.witnesses
  have x := cap.left
  have y := cap.right
  exact ⟨cap.long,⟨x.enough,fw.trans_lt x.protected_limit,fw.trans_lt x.priority_limit⟩,
    ⟨y.enough,bw.trans_lt y.protected_limit,bw.trans_lt y.priority_limit⟩,cap.deficit,cap.discarded⟩

end
end CubicHP.Ratio.LocalPlan
