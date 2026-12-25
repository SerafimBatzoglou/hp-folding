module

public import SquareFold.Transport
public import SquareFold.Projection

/-! Restrict the clock to any subsequence of the ranks. All arc
lengths between the retained ranks, including the closing arc, are
unchanged. The omitted ranks still contribute their full spacings. -/
@[expose] public section
namespace SquareFold.Circle

variable {k n m j : ℕ} {f : Fin k → Fin n} {c : Fin n → Bool} {g : Fin n → ℕ}

def merged (g : Fin n → ℕ) (f : Fin k → Fin n) (i : Fin k) :=
  (dist g (f i) (f (next i))).toNat

theorem merged_gap (g : Fin n → ℕ) (f : Fin k → Fin n) (i : Fin k) :
    (merged g f i : ℤ) = dist g (f i) (f (next i)) :=
  Int.toNat_of_nonneg (dist_nonneg _ _ _)

theorem merged_pre (hf : StrictMono f) (g : Fin n → ℕ) (z i : Fin k) (hz : z.val=0) :
    pre (merged g f) i.val = pre g (f i).val - pre g (f z).val := by
  obtain ⟨t,ht⟩ := i
  induction t with
  | zero =>
    rw [show (⟨0,ht⟩ : Fin k) = z from Fin.ext hz.symm,hz,pre,sub_self]
  | succ t ih =>
    let i : Fin k := ⟨t,by omega⟩
    have e : next i = ⟨t+1,ht⟩ := by simp [i,next,ht]
    have a : (f i).val ≤ (f ⟨t+1,ht⟩).val := (hf (show i < ⟨t+1,ht⟩ from Nat.lt_succ_self t)).le
    rw [pre,dite_eq_left i.isLt,ih i.isLt]
    change pre g (f i).val - pre g (f z).val + (merged g f i:ℤ) = _
    rw [merged_gap,e,dist,ite_eq_left a]
    omega

theorem merged_total (hf : StrictMono f) (g : Fin n → ℕ) (size : 2 ≤ k) :
    pre (merged g f) k = pre g n := by
  let z : Fin k := ⟨0,by omega⟩
  let i : Fin k := ⟨k-1,by omega⟩
  have last : i.val+1=k := by dsimp only [i]; omega
  have seam : next i = z := by simp [next,last,z]
  have u : (f z).val < (f i).val := hf (show z < i by simp only [Fin.lt_def,i,z]; omega)
  have eq : pre (merged g f) (i.val+1) = pre g n := by
    rw [pre,dite_eq_left i.isLt,merged_pre hf g z i rfl]
    change pre g (f i).val - pre g (f z).val + (merged g f i:ℤ) = _
    rw [merged_gap,seam,dist,ite_eq_right (not_le.mpr u)]
    omega
  rwa [last] at eq

theorem merged_dist (hf : StrictMono f) (g : Fin n → ℕ) (size : 2 ≤ k) (i l : Fin k) :
    dist g (f i) (f l) = dist (merged g f) i l := by
  let z : Fin k := ⟨0,by omega⟩
  have eq : (f i).val ≤ (f l).val ↔ i.val ≤ l.val := hf.le_iff_le
  rw [dist,dist,merged_pre hf g z i rfl,merged_pre hf g z l rfl,merged_total hf g size]
  simp only [eq]
  split <;> omega

theorem period_more (v : valid m j c g) : (n:ℤ) < pre g n := by
  have ex : ∃ i, g i ≠ 1 := by
    by_contra! h
    have u : units g = n := by simp [units,h]
    exact v.2.2.2.2.ne u
  obtain ⟨i,h⟩ := ex
  have p := v.2.2.1
  have a := pre_inc p 0 i.val (Nat.zero_le _) i.isLt.le
  rw [pre.eq_1] at a
  have b := pre_inc p (i.val+1) n i.isLt le_rfl
  rw [pre.eq_2,dite_eq_left i.isLt] at b
  have := p i
  change (n:ℤ)-((i.val+1:ℕ):ℤ) ≤ pre g n - (pre g i.val + (g i:ℤ)) at b
  omega

theorem merged_units (v : valid m j c g) (hf : StrictMono f) (size : 2 ≤ k) :
    units (merged g f) < k := by
  by_contra! h
  have full : Finset.univ.filter (fun i => merged g f i = 1) = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [Finset.card_fin]; exact h)
  have all : merged g f = fun _ => 1 := by
    funext i
    exact (Finset.mem_filter.mp (full.symm ▸ Finset.mem_univ i :
      i ∈ Finset.univ.filter (fun i => merged g f i = 1))).2
  have eq := merged_total hf g size
  rw [all,pre_ones _ le_rfl] at eq
  have sz := Fintype.card_le_of_injective f hf.injective
  simp only [Fintype.card_fin] at sz
  have := period_more v
  omega

theorem lift_merged (hf : StrictMono f) (size : 2 ≤ k) (g : Fin n → ℕ) (p : Plan k) :
    (renamePlan f p).accepts g = p.accepts (merged g f) ∧
    (renamePlan f p).value g = p.value (merged g f) :=
  relabel f (merged_dist hf g size) p

end SquareFold.Circle
