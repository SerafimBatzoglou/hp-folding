module

public import HP3D.SixRate

/-! Every allowed six-level price, with arbitrary nonnegative integer tangent parameters, is physically earned. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


variable {M : Limit} {V K ε : ℝ}

theorem rate_bound (e : 0 < ε) (k : 0 < K)
    (p : ∀ δ, 0 < δ → δ ≤ ε → ∀ᶠ t in M.net, V ≤ t.score + δ*K) : V ≤ M.Q := by
  by_contra! g
  let δ := min ε ((V-M.Q)/(2*K))
  have a : 0 < δ := lt_min e (div_pos (sub_pos.mpr g) (by positivity))
  have b : δ ≤ ε := min_le_left ..
  have c : δ*(2*K) ≤ V-M.Q := (le_div_iff₀ (by positivity : 0 < 2*K)).mp (min_le_right ..)
  have h : V ≤ M.Q+δ*K := le_of_tendsto_of_tendsto tendsto_const_nhds
    (M.score_tends.add_const (δ*K)) (p δ a b)
  linarith only [g,c,h]

open Tiles Tiles.Sweep

theorem six_earns {lo hi r m : ℕ} (c : Covers M lo hi) (p : (lo,r,m) ∈ menu) (u v : ℕ) :
    Earns M (Bid.six u v r m).money := by
  obtain ⟨V,hv,hp⟩ := regular_pay (p:=(Bid.six u v r m).money) M (Bid.six u v r m).form.continues
  have pos : 0 < constant u v r m := by unfold constant factor; positivity
  refine ⟨V,hp,rate_bound (ε:=1/1000) (K:=coefficient V (constant u v r m))
    (by norm_num) (by unfold coefficient; positivity) ?_⟩
  intro δ a b
  obtain ⟨χ,C,S,_,_⟩ := id c
  filter_upwards [scales S a b,MaskRows.regularity c p a,hv.long a] with t z h reg
  obtain ⟨n,g,L,P,W,w,s,d,small⟩ := z
  obtain ⟨boards,⟨ρ,acc⟩,_,_,prec⟩ := h
  have e := length_eq t
  obtain ⟨left,right,i,j,eqn,l,q⟩ := pieces e
  obtain ⟨F,f⟩ := d.setup q
  obtain ⟨G,o⟩ := d.setup l
  have x := Sweep.combined f o n e eqn (f.realize acc prec boards u v)
    (o.realize acc prec boards u v) a.le
  apply recover pos.le e d.layout a g small
  rw [two_mul]
  exact le_trans (add_le_add (f.payment reg) (o.payment reg)) x

theorem physical (skew : Earns M Bid.skew.money)
    (steep : Earns M Bid.steep.money) (strip : Earns M Bid.strip.money)
    (depth : ∀ j, j < 12 → Earns M (Bid.variableDepth j).money) : Physical menu M := by
  intro lo hi c b e
  cases b with
  | skew => exact skew
  | steep => exact steep
  | strip => exact strip
  | variableDepth j => exact depth j (by simpa [Bid.allowed] using e)
  | six u v r m => exact six_earns c (by simpa [Bid.allowed] using e) u v

end HP3D.Profile.Runs
