module

public import HP3D.DepthWindow

/-! Any bid exceeding the limiting score must emit a positive density of columns. This excludes division by zero without imposing a condition on the input. -/
@[expose] public section
namespace HP3D.Profile.Runs.Depth
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


def Key.bound (t : Key) :=
  t.slope+131072*10+1024*t.l*4+3840*t.p+4096*t.s+6144*t.v

theorem credit_le (t : Key) (b : Block t.k) : credit t b.toChoice ≤ ((t.bound*b.n:ℕ):ℤ) := by
  have w := b.ok.wide
  have a := b.ok.rise
  have c := b.ok.bit
  have q := b.ok.cut
  have g : adjustment b.toChoice ≤ 10*(b.n:ℤ) := by
    unfold adjustment
    split_ifs <;> omega
  have x := mul_le_mul_of_nonneg_left
    (show 4*(b.q:ℤ)-b.a-b.c ≤ 4*b.n by omega) (show 0 ≤ 1024*(t.l:ℤ) by positivity)
  have y := mul_le_mul_of_nonneg_left
    (show (b.a:ℤ)+b.c ≤ b.n by omega) (show 0 ≤ 3840*(t.p:ℤ) by positivity)
  have u := mul_le_mul_of_nonneg_left
    (show ((min b.e 2:ℕ):ℤ) ≤ b.n by omega) (show 0 ≤ 4096*(t.s:ℤ) by positivity)
  have v := mul_le_mul_of_nonneg_left
    (show ((min 2 (b.e-2):ℕ):ℤ) ≤ b.n by omega) (show 0 ≤ 6144*(t.v:ℤ) by positivity)
  unfold credit Key.bound
  unfold adjustment at g
  push_cast at *
  linarith only [g,x,y,u,v]

theorem cost_le (j : ℕ) (l : List ℕ) :
    (l.map (charge j)).sum ≤ (key j).bound * (l.flatMap (emit j)).length := by
  induction l with
  | nil => simp
  | cons m l ih =>
    rw [List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append,Nat.mul_add]
    refine Nat.add_le_add ?_ ih
    have d := spec j m
    cases f : pick j m with
    | none =>
      rw [f,CoversPrice] at d
      exact d.1.le.trans (Nat.zero_le _)
    | some b =>
      rw [f,CoversPrice] at d
      simp only [emit,f,Option.toList_some,List.flatMap_singleton,b.size]
      exact Int.ofNat_le.mp (d.2.trans (credit_le _ b))

theorem positive_width {L : Limit} {j : ℕ} {V χ : ℝ} (e : j < 12)
    (v : Regular L (income (Bid.variableDepth j).money) V) (d : L.Q < V)
    (g : Regular L (fun a => (stream j a).length) χ) : 0 < χ := by
  have u : V ≤ ((key j).bound/131072:ℝ)*χ := by
    refine le_of_tendsto_of_tendsto' v.limit (g.limit.const_mul _) fun t => ?_
    rw [income_eq _ e,stream_eq,← mul_div_assoc,div_le_div_iff_of_pos_right t.len_pos,
      div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact_mod_cast cost_le j (sizes 1 t.block)
  have p : 0 ≤ L.Q := L.score_exists.choose_spec.1.1
  by_contra! a
  exact (p.trans_lt d).not_ge (u.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) a))

end HP3D.Profile.Runs.Depth
