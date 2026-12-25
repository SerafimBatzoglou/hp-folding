module

public import HP3D.TerminalEvent

/-! Every qualifying event pays, whether it restores a site, was already canceled or was consumed as a partner. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

namespace Terminal
open Run

def award (z : Scene) := if S z then (5:ℝ) else 9
def extra (z : Scene) := 5*flag short z + 9*flag long z

theorem amount : ∀ᶠ z in bulk, extra z = if qualifies z then award z else 0 := by
  filter_upwards [short_iff,long_iff] with z s l
  by_cases k : S z
  · have e : ¬long z := fun m => (l.mp m.1).2.1 k
    simp [extra,flag,qualifies,e,award,k]
  have e : ¬short z := fun m => k (s.mp m.1).2.2
  simp [extra,flag,qualifies,e,award,k]

theorem end_flags : ∀ᶠ z in bulk, qualifies z → blocked z ∧ ¬blocked (ahead.go z) ∧
    (canceled z → ¬S z) := by
  filter_upwards [qualifying,blocked_iff,ahead.via blocked_iff,short_iff,long_iff]
    with z p g t s l h
  obtain ⟨d,u,_,e,_⟩ := p h
  refine ⟨g.mpr ⟨d,(wall_iff.mp u).1⟩,fun y => e (t.mp y).1,fun c r => ?_⟩
  rcases h with h|h
  · exact (s.mp h.1).2.1 (Release.head_info z.fits c).2.2.1
  exact (l.mp h.1).2.1 r

theorem balance_at : ∀ᶠ z in bulk, remainder z =
    (if blocked z ∧ ¬blocked (ahead.go z) then
      if canceled z then (if S z then 0 else 9)
      else if erased (before.go z) then award z else 0
    else 0) := by
  filter_upwards [ahead_eq,before_eq] with z a b
  simp only [remainder,Patch.balance,blocked,Move.go,a.1,a.2,b.1,b.2,erased,award,S,sees,unitR]
  split_ifs <;> norm_num [*]

def payable (z : Scene) := qualifies z ∨ lastZero z
def allocation (z : Scene) := extra z + 9*flag lastZero z

theorem bill : ∀ᶠ z in bulk, allocation z = if payable z then award z else 0 := by
  filter_upwards [amount,zero_iff,qualifying,long_partner] with z a t q g
  rw [allocation,a]
  by_cases p : lastZero z
  · have d := (t.mp p).2.1
    have u : ¬qualifies z := fun h => (q h).2.2.2.1 d
    simp [payable,u,p,award,g d,flag]
  simp [payable,p,flag]

theorem payment_flags : ∀ᶠ z in bulk, payable z → blocked z ∧ ¬blocked (ahead.go z) ∧
    (canceled z → ¬S z) := by
  filter_upwards [end_flags,zero_iff,access_info,blocked_iff,ahead.via blocked_iff,long_partner]
    with z u t e b v g h
  rcases h with h|h
  · exact u h
  obtain ⟨d,n,f,j⟩ := t.mp h
  exact ⟨b.mpr ⟨d,(wall_iff.mp (e (.inl j)).1).1⟩,fun p => f (v.mp p).2,fun _ => g n⟩

theorem unaltered : ∀ᶠ z in bulk, payable z → ¬erased z → remainder z = award z := by
  filter_upwards [payment_flags,balance_at,erase_iff] with z v b e h n
  obtain ⟨u,t,l⟩ := v h
  rw [b,ite_eq_left (And.intro u t)]
  by_cases c : canceled z
  · simp [c,l c,award]
  have f : erased (before.go z) := not_not.mp (fun g => n (e.mpr ⟨⟨u,c⟩,g⟩))
  rw [ite_eq_right c,ite_eq_left f]

theorem unspent : ∀ᶠ z in bulk, allocation z + 2*Bond.gate restored Bond.load z ≤
    remainder z + Revision.savedCost restored z := by
  filter_upwards [bill,returned,load_bound,Revision.cost_at restored,unaltered]
    with z a e b v t
  rw [a]
  by_cases p : restored z
  · obtain ⟨u,q⟩ := e.mp p
    change payable z at q
    rw [ite_eq_left q,Bond.gate,ite_eq_left p,v u p,award]
    by_cases d : S z <;> simp only [d,ite_true,ite_false] <;>
      linarith only [b p,remainder_ge z]
  have k : Revision.savedCost restored z = 0 :=
    ite_eq_right (show ¬Revision.mask restored z z.i from p)
  rw [k,Bond.gate,ite_eq_right p,mul_zero,add_zero,add_zero]
  split
  next q => exact (t q (fun d => p (e.mpr ⟨d,q⟩))).symm.le
  exact remainder_ge z

theorem earned (L : Limit) :
    7 + 2*L.rate positive + Sample.neutral (forcedPrice L.rate) +
      5*prob L short + 9*prob L long ≤ 2*L.Q := by
  have a := (Fixed.flag short).scale 5
  have b := (Fixed.flag long).scale 9
  have c := Bond.fixed_gate restored Bond.load_fixed
  have f := Fixed.flag lastZero
  have e := compare L (((a.add b).add (f.scale 9)).add (c.scale 2))
    (remainder_fixed.add (Revision.cost_fixed restored)) unspent
  rw [add L ((a.add b).add (f.scale 9)) (c.scale 2),add L (a.add b) (f.scale 9),
    scale L f,add L a b,scale L (Fixed.flag short),
    scale L (Fixed.flag long),scale L c,add L remainder_fixed (Revision.cost_fixed _)] at e
  unfold prob
  have h := compare L (Fixed.const 0) f (by filter_upwards with z; exact flag_ge ..)
  rw [const L] at h
  linarith only [h,e,Revision.consequence restored L valid]

end Terminal
end Scene
end
end HP3D.Profile
