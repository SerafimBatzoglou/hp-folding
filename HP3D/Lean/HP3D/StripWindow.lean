module

public import HP3D.StripBalancePay

/-! Five positive gap flags suffice for all nine remaining affine offers. Right padding can affect only the last four tests of a sample. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


namespace Detour.Library.Affine

abbrev Five := Bool → Bool → Bool → Bool → Bool → Bool

def atGap (p : Five) : Test := fun a i =>
  p (positive a i) (positive a (i+1)) (positive a (i+2))
    (positive a (i+3)) (positive a (i+4))

def probe (p : Five) (f : Flags) : Bool :=
  p (f[0]?.getD false) (f[1]?.getD false) (f[2]?.getD false)
    (f[3]?.getD false) (f[4]?.getD false)

def hits (p : Five) : Flags → ℕ
  | [] => 0
  | x::f => (if probe p (x::f) then 1 else 0) + hits p f

theorem probe_in (p : Five) (a : Gaps) {s n : ℕ} (h : s+n ≤ a.length) (e : 5 ≤ n) :
    probe p (flags (segment a s n)) = atGap p a s := by
  have r (i : ℕ) (k : i < n) :
      (flags (segment a s n))[i]?.getD false = positive a (s+i) := by
    rw [List.getElem?_eq_getElem (by rw [flags,List.length_map,size h]; exact k)]
    simp only [flags,List.getElem_map,segment,List.getElem_take,List.getElem_drop,
      positive,Scan.gap,List.getElem?_eq_getElem (show s+i<a.length by omega),
      Option.getD_some,ne_eq,Nat.pos_iff_ne_zero]
  rw [probe,atGap,r 0 (by omega),r 1 (by omega),r 2 (by omega),r 3 (by omega),r 4 (by omega),
    add_zero]

theorem hits_le (p : Five) (f : Flags) : hits p f ≤ f.length := by
  induction f with
  | nil => exact le_rfl
  | cons x f h => rw [hits,List.length_cons]; split <;> omega

theorem hit_diff (p : Five) (a : Gaps) {s n : ℕ} (h : s+n ≤ a.length) :
    hits p (flags (segment a s n)) ≤ count (atGap p) a s n + 4 ∧
      count (atGap p) a s n ≤ hits p (flags (segment a s n)) + 4 := by
  induction n generalizing s with
  | zero => simp [count,flags,segment,hits]
  | succ n ih =>
    by_cases e : 5 ≤ n+1
    · have x := probe_in p a h e
      have y : flags (segment a s (n+1)) =
          decide (0<a[s]'(by omega)) :: flags (segment a (s+1) n) := by
        rw [segment,List.drop_eq_getElem_cons (by omega : s<a.length),List.take_succ_cons]
        rfl
      rw [y] at x
      rw [y,hits,x,count_cons]
      have := ih (s:=s+1) (by omega)
      omega
    have r := hits_le p (flags (segment a s (n+1)))
    rw [flags,List.length_map,size h] at r
    have q : count (atGap p) a s (n+1) ≤ n+1 := by
      unfold count
      exact (sum_le_sum (g:=fun _ => 1) fun j _ => by split <;> omega).trans (by simp)
    unfold flags
    omega

noncomputable def density (p : Five) (t : Sample) : ℝ :=
  hits p (flags t.block) / (t.len:ℝ)

theorem converges (L : Limit) (p : Five) :
    Tendsto (density p) L.net (𝓝 (L.rate (atGap p))) := by
  have b := L.ends.const_mul 4
  rw [mul_zero] at b
  have l := (L.tends (atGap p)).sub b
  have u := (L.tends (atGap p)).add b
  rw [sub_zero] at l
  rw [add_zero] at u
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le l u
  · intro t
    change (count (atGap p) t.a t.s t.len : ℝ) / t.len - 4*(1/t.len) ≤
      (hits p (flags t.block):ℝ)/t.len
    rw [sub_le_iff_le_add,← mul_div_assoc,mul_one,← add_div]
    apply div_le_div_of_nonneg_right _ t.len_pos.le
    exact_mod_cast (hit_diff p t.a (n:=t.len) t.fits).2
  intro t
  change (hits p (flags t.block):ℝ)/t.len ≤
    (count (atGap p) t.a t.s t.len : ℝ) / t.len + 4*(1/t.len)
  rw [← mul_div_assoc,mul_one,← add_div]
  apply div_le_div_of_nonneg_right _ t.len_pos.le
  exact_mod_cast (hit_diff p t.a (n:=t.len) t.fits).1

end Detour.Library.Affine

end HP3D.Profile.Runs.Strip
