module
public import TriAPX.Detour
public import Mathlib.Data.Finset.Sort

/-! Choose one witness per corner and sort the six distinct times in
order along the actual circuit. Bound their cyclic time gaps. -/
@[expose] public section
namespace TriAPX
open Finset

theorem Circuit.travel (C : Circuit) {i j : ℕ} (ij : i ≤ j) (jl : j ≤ C.len) :
    gauge (C.p i - C.p j) ≤ (j : ℤ)-i := by
  induction ij with
  | refl => simp [gauge]
  | @step n _ ih =>
    have b := ih (by omega)
    have a := gauge_dir (C.step n jl)
    rw [gauge_flip] at a
    have t := gauge_triangle (C.p i) (C.p n) (C.p n.succ)
    rw [Nat.succ_eq_add_one] at t ⊢
    omega

structure Stops (C : Circuit) (R d : ℤ) where
  time : Ray → ℕ
  dir : Ray ≃ Ray
  sorted : StrictMono time
  bound : ∀ i, time i < C.len
  point : ∀ i, Witness (C.center R) R d (dir i) (C.p (time i))

variable {E R d : ℤ} {C : Circuit}

theorem Circuit.stops (s : Scale E R d) (per : (C.len : ℤ) ≤ 6*R+E)
    (mass : 3*R^2-E*R ≤ (C.disk.card : ℤ)) : Nonempty (Stops C R d) := by
  choose t ht close using C.corner s per mass
  have near (i) : Witness (C.center R) R d i (C.p (t i)) := close i
  have := s.sizes
  have inj : Function.Injective t := by
    intro i j eq
    by_contra ne
    have a := ((near i).apart (near j) ne (by omega)).1
    rw [eq,show gauge (C.p (t j) - C.p (t j)) = 0 by simp [gauge]] at a
    omega
  let T := univ.image t
  have count : T.card = 6 := by
    rw [show T = univ.image t from rfl,card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  let e := T.orderEmbOfFin count
  have hit (i : Ray) : ∃ j, t j = e i := by
    obtain ⟨j,_,p⟩ := mem_image.mp (T.orderEmbOfFin_mem count i)
    exact ⟨j,p⟩
  choose dir eq using hit
  have di : Function.Injective dir := by
    intro i j a
    exact e.injective ((eq i).symm.trans ((congrArg t a).trans (eq j)))
  refine ⟨e,Equiv.ofBijective dir di.bijective_of_finite,e.strictMono,?_,?_⟩
  · intro i
    exact (eq i) ▸ ht (dir i)
  intro i
  rw [←eq]
  exact near _

namespace Stops
variable (W : Stops C R d)

def gap (i : Ray) : ℤ :=
  (W.time (i+1) : ℤ) - W.time i + if i = 5 then (C.len : ℤ) else 0

theorem sum : ∑ i, W.gap i = (C.len : ℤ) := by
  have inj : Function.Injective (fun i : Ray => i+1) := by
    have t : ∀ i j : Ray, i+1 = j+1 → i = j := by decide +kernel
    exact fun _ _ => t _ _
  have shift : (∑ i : Ray, (W.time (i+1) : ℤ)) = ∑ i : Ray, (W.time i : ℤ) :=
    (Equiv.ofBijective _ inj.bijective_of_finite).sum_comp (fun i => (W.time i : ℤ))
  simp only [gap,sum_add_distrib,sum_sub_distrib,shift,sub_self,zero_add]
  simp

theorem forward {i : Ray} (ne : i ≠ 5) : W.time i < W.time (i+1) :=
  W.sorted ((show ∀ j : Ray, j ≠ 5 → j < j+1 by decide +kernel) i ne)

theorem chord (i : Ray) :
    gauge (C.p (W.time i)-C.p (W.time (i+1))) ≤ W.gap i := by
  unfold gap
  by_cases e : i = 5
  · rw [ite_eq_left e]
    have x := C.travel (W.bound i).le le_rfl
    have y := C.travel (Nat.zero_le _) (W.bound (i+1)).le
    rw [C.loop] at x
    have := gauge_triangle (C.p (W.time i)) (C.p 0) (C.p (W.time (i+1)))
    omega
  rw [ite_eq_right e,add_zero]
  exact C.travel (W.forward e).le (W.bound _).le

theorem distinct (i : Ray) : W.dir i ≠ W.dir (i+1) :=
  fun eq => (show ∀ k : Ray, k ≠ k+1 by decide +kernel) i (W.dir.injective eq)

theorem lower (hr : 0 ≤ R) (i : Ray) : R-240*d ≤ W.gap i :=
  ((W.point i).apart (W.point (i+1)) (W.distinct i) hr).1.trans (W.chord i)

theorem upper (hr : 0 ≤ R) (per : (C.len : ℤ) ≤ 6*R+E) (i : Ray) :
    W.gap i ≤ R+E+1200*d := by
  have t := single_le_sum (f := fun j => W.gap j - (R-240*d))
    (fun j _ => sub_nonneg.mpr (W.lower hr j)) (mem_univ i)
  rw [sum_sub_distrib,W.sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at t
  omega

theorem neighbors (s : Scale E R d) (per : (C.len : ℤ) ≤ 6*R+E) (i : Ray) :
    NextRay (W.dir i) (W.dir (i+1)) := by
  have := s.sizes
  have h : 0 ≤ R := by omega
  by_contra bad
  have a := ((W.point i).apart (W.point (i+1)) (W.distinct i) h).2 bad
  have b := (W.chord i).trans (W.upper h per i)
  omega

end Stops
end TriAPX
