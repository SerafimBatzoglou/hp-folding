module

public import CubicHP.IntervalSpecial

/-! Exhaust the four forward menus against the regular cases and
the explicit alternatives. The check uses the graph's own rule book. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval
open Bands

def extra (l h : Bool) : Menu :=
  [([4,513,4,513],weightOf .plain15 l h),
   ([star,8200,513,2],weightOf .u70 l h),
   ([8200,513,131200,2],weightOf .u65 l false),
   ([32800,513,131200,2],weightOf .u70 l h),
   ([32816,513,2],weightOf .u35 l h),
   ([8200,513,8200,star],weightOf .u50 l false),
   ([4,513,4,star],weightOf .plain15 l h),
   ([star,8200,star,2],weightOf .u70 l h),
   ([star,8200,star,star,2],weightOf .u70 l h),
   ([star,8200,star,star,star,2],weightOf .u70 l h),
   ([295216,star,2],weightOf .u35 l h),
   ([295216,star,star,2],weightOf .u35 l h),
   ([295216,star,star,star,2],weightOf .u35 l h),
   ([295216,star,star,star,star,2],weightOf .u35 l h),
   ([4,star,2],weightOf .plain15 l h),
   ([4,star,star,2],weightOf .plain15 l h),
   ([4,star,star,star,2],weightOf .plain15 l h),
   ([4,star,star,star,star,2],weightOf .plain15 l h)]

theorem extra_ok {l h : Bool} {ms s : Stream} {n : ℕ} (e : (ms,n) ∈ extra l h)
    (p : Opened ms s) : Can l h s n := by
  simp only [extra,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at e
  rcases e with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact two_rule p
  · exact delay_rule (ms := [513]) p
  · exact seven_three p
  · exact seven_five p
  · exact lead_rule (ms := [513]) (m := 32816) p (by decide)
  · exact spaced_three p
  · exact two_rule p
  · exact delay_rule (ms := [star]) p
  · exact delay_rule (ms := [star,star]) p
  · exact delay_rule (ms := [star,star,star]) p
  · exact lead_rule (ms := [star]) (m := 295216) p (by decide)
  · exact lead_rule (ms := [star,star]) (m := 295216) p (by decide)
  · exact lead_rule (ms := [star,star,star]) (m := 295216) p (by decide)
  · exact lead_rule (ms := [star,star,star,star]) (m := 295216) p (by decide)
  · exact join_rule (ms := []) (m := star) p
  · exact join_rule (ms := [star]) (m := star) p
  · exact join_rule (ms := [star,star]) (m := star) p
  · exact join_rule (ms := [star,star,star]) (m := star) p

def verified (l h : Bool) :=
  (book l h).all fun z => regular (masks z.1) || decide ((masks z.1,z.2) ∈ extra l h)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem verified_all : ∀ l h, verified l h = true := by decide +kernel

theorem all_rules (l h : Bool) : AllRules l h := by
  intro k n m s p
  have e := List.all_eq_true.mp (verified_all l h) (k,n) m
  rcases Bool.or_eq_true_iff.mp e with z|z
  · exact Can.regular m z p
  exact extra_ok (of_decide_eq_true z) p

theorem expansion {w : Word} {l h i j : Bool} {n : ℕ}
    (p : Earn (menu l h false) (Run.lines w i j) n) :
    Can l h (row w i j) n :=
  (physical w i j).earns (all_rules l h) p

end CubicHP.Ratio.Frontier.Interval
