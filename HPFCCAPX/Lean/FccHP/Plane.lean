module

public import FccHP.Flat

/-! Plane propagation with explicit margins in a region without bends. -/
@[expose] public section
namespace FccHP

variable {x y z d n : Site} {R : ℕ}

theorem tilt_basis (h : n ∈ tilts) :
    ∃ p ∈ dirs, ∃ q ∈ dirs, dot p n = 0 ∧ dot q n = 0 ∧
      p.1 = 1 ∧ p.2.1 = 0 ∧ q.1 = 0 ∧ q.2.1 = 1 := by
  have test : ∀ m ∈ tilts, ∃ p ∈ dirs, ∃ q ∈ dirs, dot p m = 0 ∧ dot q m = 0 ∧
      p.1 = 1 ∧ p.2.1 = 0 ∧ q.1 = 0 ∧ q.2.1 = 1 := by decide +kernel
  exact test _ h

theorem tilt_eq (h : n ∈ tilts) (i : x.1 = y.1) (j : x.2.1 = y.2.1)
    (k : dot x n = dot y n) : x = y := by
  refine Prod.ext i (Prod.ext j ?_)
  simp only [tilts,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [dot,i,j] at k <;> omega

theorem dot_zscale (a b : Site) (t : ℤ) : dot (t • a) b = t * dot a b := by
  simp only [dot,Prod.smul_fst,Prod.smul_snd,zsmul_eq_mul,Int.cast_id,Int.mul_add,Int.mul_assoc]

theorem zalong (e : d ∈ dirs) (x : Site) {i : ℤ} (b : Small R i) :
    x+i • d ∈ box R x := by
  unfold Small at b
  by_cases m : 0 ≤ i
  · have j : i • d = i.toNat • d := by rw [← natCast_zsmul,Int.toNat_of_nonneg m]
    rw [j]
    exact box_mono (along_box e x _) (by omega)
  · have j : i • d = (-i).toNat • (-d) := by
      rw [← natCast_zsmul,Int.toNat_of_nonneg (by omega),neg_zsmul,zsmul_neg,neg_neg]
    rw [j]
    exact box_mono (along_box (dir_neg e) x _) (by omega)

namespace Fold
variable {w : Word} {f : Fold w}

def NoBend (f : Fold w) (R : ℕ) (x : Site) := ∀ y ∈ box R x, ¬ f.BendSite y

theorem NoBend.shift {r s : ℕ} (a : f.NoBend R x) (m : y ∈ box r x)
    (le : r+s ≤ R := by omega) : f.NoBend s y :=
  fun _ l => a _ (box_mono (box_add m l) le)

theorem Flat.run (a : f.Flat n x) (u : d ∈ dirs) (e : dot d n = 0)
    (c : f.Clean (R+4) x) (h : f.NoBend (R+2) x) :
    f.Same x (x+R • d) ∧ f.Flat n (x+R • d) := by
  induction R with
  | zero => rw [zero_nsmul,add_zero]; exact ⟨Iff.rfl,a⟩
  | succ i ih =>
    obtain ⟨l,b⟩ := ih (c.shrink (by omega)) (fun _ m => h _ (box_mono m (by omega)))
    have k := along_box u x i
    obtain ⟨s,g⟩ := b.slide u e (c.shift k) (h.shift (s := 1+1) k)
    rw [succ_nsmul,← add_assoc]
    exact ⟨l.trans s,g⟩

theorem Flat.zrun (a : f.Flat n x) (u : d ∈ dirs) (e : dot d n = 0)
    (c : f.Clean (R+4) x) (h : f.NoBend (R+2) x) {i : ℤ} (b : Small R i) :
    f.Same x (x+i • d) ∧ f.Flat n (x+i • d) := by
  unfold Small at b
  by_cases m : 0 ≤ i
  · have j : i • d = i.toNat • d := by rw [← natCast_zsmul,Int.toNat_of_nonneg m]
    rw [j]
    exact a.run u e (c.shrink (by omega)) (fun _ l => h _ (box_mono l (by omega)))
  · have j : i • d = (-i).toNat • (-d) := by
      rw [← natCast_zsmul,Int.toNat_of_nonneg (by omega),neg_zsmul,zsmul_neg,neg_neg]
    rw [j]
    exact a.run (dir_neg u) (by rw [dot_neg,e,neg_zero]) (c.shrink (by omega))
      (fun _ l => h _ (box_mono l (by omega)))

theorem Flat.plane (a : f.Flat n x) (c : f.Clean (2*R+4) x) (h : f.NoBend (2*R+2) x)
    (m : y ∈ box R x) (e : dot x n = dot y n) : f.Same x y ∧ f.Flat n y := by
  obtain ⟨p,i,q,j,g,k,p1,p2,q1,q2⟩ := tilt_basis a.1
  let l := y.1 - x.1
  let r := y.2.1 - x.2.1
  have bounds : Small R l ∧ Small R r := by
    simp only [box,band,Finset.mem_product,Finset.mem_Icc] at m
    unfold Small l r
    omega
  have eq : x+l • p+r • q = y := by
    apply tilt_eq a.1
    · simp [p1,q1,l]
    · simp [p2,q2,r]
    · rw [dot_add,dot_add,dot_zscale,dot_zscale,g,k]; simpa using e
  obtain ⟨l1,t⟩ := a.zrun i g (c.shrink (by omega))
    (fun _ s => h _ (box_mono s (by omega))) bounds.1
  have z := zalong i x bounds.1
  obtain ⟨l2,v⟩ := t.zrun j k (c.shift z) (h.shift z) bounds.2
  rw [eq] at l2 v
  exact ⟨l1.trans l2,v⟩

end Fold
end FccHP
