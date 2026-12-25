module

public import SquareFold.CutMoves
public import SquareFold.Plan

/-! Propagation through the local rule table and the gap transfer. -/
@[expose] public section
namespace SquareFold.Sweep
open SquareHP Rung Circle

variable {n R : ℤ} {M : ℤ → Prop} {i o : Mask} {z t : Data} {k l : ℕ}
  {d e h x : ℤ} {F I G J : Prop}

theorem price_bounded {p : Segment n R M i.rays k}
    {a : p.d = z.d} {b : p.e = z.e} {r : p.output = o.rays}
    {price : k = l} (u : Bounded p.layer 1) :
    Bounded (Built.ofPrice p a b r price).seg.layer 1 := by
  subst l
  exact u

theorem pack_bounded {p : Layer d e h x F I G J} {input output : Rays}
    {fi : F → input.left} {ii : I → input.right}
    {go : output.left → G} {jo : output.right → J}
    {room : d+e < R} {par : d%2=e%2} {earn : p.Pays n R M k}
    (u : Bounded p 1) :
    Bounded (Segment.pack p input output fi ii go jo room par earn).layer 1 := u

theorem tall_narrow {hh : 3 ≤ h} {hd : h ≤ d} {ed : d%2=h%2} :
    Narrow (tall d h hh hd ed).path d 1 := by apply rise_narrow; omega

theorem short_narrow {hd : 1 ≤ d} {ed : d%2=1} :
    Narrow (short d hd ed).path d 1 := by apply rise_narrow; omega

set_option maxHeartbeats 2000000 in
theorem build_bounded (q : Rule) (ok : Rule.valid i z q) (m : Marked R M z)
    (room : z.d+z.e < R) (outer : R < n) :
    Bounded (build q ok m room outer).seg.layer 1 := by
  cases q <;> simp only [build]
  all_goals try apply price_bounded
  all_goals
    dsimp only [Segment.evenLink,Segment.longLink,Segment.switched,Segment.rightward,
      Segment.leftward,Segment.hookLeft,Segment.hookRight,Segment.hooks,Segment.extraRight,
      Segment.extraLeft]
    apply pack_bounded
  · apply Bounded.pair_of <;> apply link_narrow
  · apply Bounded.pair_of <;> apply tall_narrow
  · apply Bounded.pair_of <;> apply tall_narrow
  · apply Bounded.pair_of <;> apply short_narrow
  · apply slideR_bounded
  · apply slideL_bounded
  · exact Bounded.pair_of (hook_narrow _ _ _ _) tall_narrow
  · exact Bounded.pair_of tall_narrow (hook_narrow _ _ _ _)
  · exact Bounded.pair_of (hook_narrow _ _ _ _) (hook_narrow _ _ _ _)
  · exact (prepare_bounded _ _ _ _ _).stack (slideR_bounded _ _ _ _)
  · exact (prepare_bounded _ _ _ _ _).rev.stack (slideL_bounded _ _ _ _)

end SquareFold.Sweep
