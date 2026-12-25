module
public import TriAPX.Order

/-! Connectedness of the inner lattice ball plus the area lower
bound forces full containment. No continuous deformation is needed. -/
@[expose] public section
namespace TriAPX
open Finset

theorem gauge_iff {z : Site} {r : ℤ} :
    gauge z ≤ r ↔ ∀ u ∈ axes, proj u z ≤ r := by
  constructor
  · exact fun h u hu => (axes_bound hu z).trans h
  intro h
  simp [axes,proj] at h
  rw [gauge_le]
  omega

theorem toward {z : Site} (nz : z ≠ 0) :
    ∃ v ∈ dirs, taxi (z-v) < taxi z ∧ gauge (z-v) ≤ gauge z := by
  obtain ⟨v,hv,p,sign⟩ := closer z nz
  refine ⟨v,hv,p,gauge_iff.mpr ?_⟩
  intro u hu
  have lim : ∀ a ∈ axes, ∀ t ∈ dirs, -1 ≤ proj a t := by decide +kernel
  have neg : ∀ a ∈ axes, -a ∈ axes := by decide +kernel
  have flip (x : Site) : proj (-u) x = -proj u x := by
    simp only [proj,Prod.fst_neg,Prod.snd_neg]
    ring
  have g := sign _ (neg _ hu)
  rw [flip,flip] at g
  have := lim _ hu _ hv
  have := axes_bound hu z
  have := gauge_nonneg z
  rw [proj_sub]
  omega

theorem Sealed.uniform {X A : Finset Site} {o : Site} {r : ℤ} (s : Sealed X A)
    (off : Disjoint X (ball o r)) {x : Site} (h : x ∈ ball o r) :
    x ∈ A ↔ o ∈ A := by
  by_cases e : x = o
  · rw [e]
  obtain ⟨v,hv,near,small⟩ := toward (sub_ne_zero.mpr e)
  have step : Adj (x-v) x := by
    rw [Adj,sub_sub_cancel]
    exact hv
  have t : x-v ∈ ball o r := by
    rw [mem_ball,sub_right_comm]
    exact small.trans (mem_ball.mp h)
  have m : x ∈ A ↔ x-v ∈ A :=
    ⟨fun a => s x a (fun b => disjoint_left.mp off b h) _ step.symm,
     fun a => s _ a (fun b => disjoint_left.mp off b t) _ step⟩
  exact m.trans (s.uniform off t)
termination_by taxi (x-o)
decreasing_by rw [sub_right_comm]; exact near

namespace Circuit
variable {E R d : ℤ} (C : Circuit)

theorem inner (s : Scale E R d) (per : (C.len : ℤ) ≤ 6*R+E)
    (mass : 3*R^2-E*R ≤ (C.disk.card : ℤ)) :
    ball (C.center R) (R-10000*d) ⊆ C.disk := by
  obtain ⟨W⟩ := C.stops s per mass
  have off := W.inner_clear s per
  have := s.sizes
  have miss := ((C.dense per mass).balls s).2
  let o := C.center R
  have many : (ball o (R-16*d) \ C.disk).card < (ball o (2*d)).card := by
    apply Int.ofNat_lt.mp
    rw [ball_card _ (by omega)]
    change ((ball o (R-16*d) \ C.disk).card : ℤ) ≤ 4*d^2 at miss
    linarith only [miss,s.positive,sq_nonneg d]
  obtain ⟨v,hv,nv⟩ := exists_mem_notMem_of_card_lt_card many
  rw [mem_ball] at hv
  have h : v ∈ ball o (R-10000*d) := mem_ball.mpr (by omega)
  have inside : v ∈ C.disk := by
    by_contra bad
    exact nv (mem_sdiff.mpr ⟨mem_ball.mpr (by omega),bad⟩)
  have center := (C.sealed.uniform off h).mp inside
  exact fun _ hx => (C.sealed.uniform off hx).mpr center

/-- Quantitative containment and order of the six witnesses in
the boundary traversal. The clock bounds include the wrapping gap. -/
theorem shape (s : Scale E R d) (per : (C.len : ℤ) ≤ 6*R+E)
    (mass : 3*R^2-E*R ≤ (C.disk.card : ℤ)) :
    ball (C.center R) (R-10000*d) ⊆ C.disk ∧
    C.disk ⊆ ball (C.center R) (R+16*d) ∧
    ∃ W : Stops C R d,
      ((∀ i, W.dir (i+1) = W.dir i + 1) ∨ (∀ i, W.dir i = W.dir (i+1) + 1)) ∧
      ∀ i, R-240*d ≤ W.gap i ∧ W.gap i ≤ R+E+1200*d := by
  obtain ⟨W⟩ := C.stops s per mass
  have := s.sizes
  have p : 0 ≤ R := by omega
  exact ⟨C.inner s per mass,((C.dense per mass).balls s).1,W,W.oriented s per,
    fun i => ⟨W.lower p i,W.upper p per i⟩⟩

end Circuit
end TriAPX
