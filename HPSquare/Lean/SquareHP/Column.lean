module

public import SquareHP.Extend

/-! The extended path uses every arm in the intended order. Its tips may
    be degree one. All twenty unit edges have the same displacement. -/
@[expose] public section
namespace SquareHP.Rails.Size.Program
variable {s : Size} {B : s.Program} {f : Fold B.schedule.tape.word}
  {c : f.graph.ConnectedComponent}

namespace Spine
variable (C : B.Spine f c)

theorem site_up (ok : C.Straight) (t : ℕ) (ht : t < 19) :
    B.lineNo (C.site t) < B.lineNo (C.site (t+2)) := by
  induction t with
  | zero =>
    apply (C.consecutive ok 0 (by decide)).mpr
    exact C.rise
  | succ t ih => exact (C.consecutive ok t (by omega)).mp (ih (by omega))

theorem even_A (t : ℕ) (ht : t ≤ 10) : (B.arm (C.site (2*t))).val < 11 := by
  by_cases h : t = 10
  · subst t
    exact C.extra_A true
  have a := B.opposite_adj f _ _ (C.site_step (2*t) (by omega))
  unfold opposite at a
  rw [C.inner (by omega),C.b_slot t (by omega)] at a
  omega

theorem even_row (ok : C.Straight) (t : ℕ) (ht : t ≤ 10) :
    B.lineNo (C.site (2*t)) = 2*t := by
  let p := fun k => (B.arm (C.site (2*k))).val
  have step (k : ℕ) (hk : k < 10) : p k < p (k+1) := by
    have a := C.site_up ok (2*k) (by omega)
    rw [show 2*k+2 = 2*(k+1) by omega,lineNo,lineNo,row,row,
      ite_eq_left (C.even_A k hk.le),ite_eq_left (C.even_A _ hk)] at a
    unfold p
    omega
  have eq := tight_steps (N := 10) p (Nat.le_of_lt_succ (C.even_A 10 le_rfl)) step t ht
  unfold p at eq
  rw [lineNo,row,ite_eq_left (C.even_A t ht),eq]

theorem site_row (ok : C.Straight) (t : ℕ) (ht : t ≤ 20) : B.lineNo (C.site t) = t := by
  by_cases h : t % 2 = 0
  · have eq := C.even_row ok (t/2) (by omega)
    rw [show 2*(t/2) = t by omega] at eq
    exact eq
  · have eq : B.lineNo (C.site (2*(t/2)+1)) = 2*(t/2)+1 := by
      rw [C.inner (by omega),C.b_row _ (by omega)]
    rw [show 2*(t/2)+1 = t by omega] at eq
    exact eq

theorem site_inj (ok : C.Straight) {t u : ℕ} (ht : t ≤ 20) (hu : u ≤ 20)
    (eq : C.site t = C.site u) : t = u := by
  have h := congrArg B.lineNo eq
  rwa [C.site_row ok _ ht,C.site_row ok _ hu] at h

def delta {f : Fold B.schedule.tape.word} (t : ℕ) (v : ℕ → HPos B.schedule.tape.word) :=
  f.pos (v (t+1)).val - f.pos (v t).val

theorem parallel (ok : C.Straight) (t : ℕ) (ht : t < 19) :
    delta (f := f) (t+1) C.site = delta (f := f) t C.site := by
  let x := C.site t
  let y := C.site (t+1)
  let z := C.site (t+2)
  have a : f.graph.Adj x y := C.site_step t (by omega)
  have b : f.graph.Adj y z := C.site_step (t+1) (by omega)
  have ne : z.val ≠ x.val := fun eq =>
    C.site_diff ok ht (congrArg B.arm (Subtype.ext eq).symm)
  have sw : (!f.page x.val y.val) = f.page y.val z.val := C.site_switch ok t ht
  rw [f.page_swap B.tailed x.property a] at sw
  have h : f.onLeft y.val z.val ↔ ¬ f.onLeft y.val x.val := by
    simpa [Fold.page] using congrArg (fun b : Bool => b = true) sw.symm
  have line := (f.sides (B.schedule.tape.capped y.val y.property)
    (show z.val ∈ f.mates y.val from b) (show x.val ∈ f.mates y.val from a.symm) ne).mp h
  rw [neg_sub] at line
  exact line

theorem column (ok : C.Straight) :
    ∃ d ∈ dirs, ∀ t, t ≤ 20 → f.pos (C.site t).val = f.pos (C.site 0).val + t • d := by
  let D := fun t => delta (f := f) t C.site
  have e (t : ℕ) (ht : t < 20) : D t = D 0 := by
    induction t with
    | zero => rfl
    | succ t ih => exact (C.parallel ok t (by omega)).trans (ih (by omega))
  refine ⟨D 0,(f.mem_mates.mp (C.site_step 0 (by decide))).2.2,?_⟩
  intro t ht
  induction t with
  | zero => simp
  | succ t ih =>
    have h : f.pos (C.site (t+1)).val - f.pos (C.site t).val = D 0 := e t ht
    rw [sub_eq_iff_eq_add.mp h,ih (by omega),add_comm (D 0),add_assoc,succ_nsmul]

end Spine
end SquareHP.Rails.Size.Program
