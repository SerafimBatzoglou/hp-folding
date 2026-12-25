module

public import HP3D.StripPlainReduction

/-! Finish a prefix proof with a single bare row. All four interiors are accepted in each orientation, and any nonempty final bridge can be sent to the opposite bare row. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


namespace Detour.Library

theorem original {i : ℕ} (h : i < 1490) : entry i ∈ allRows := by
  have a : i%1584<1490 := by omega
  rw [entry,dite_eq_left a]
  exact List.getElem_mem ..

namespace Bare

def index (p : Bool) := if p then 723 else 0

theorem old (p : Bool) : entry (index p) ∈ allRows :=
  original (by cases p <;> decide)

set_option maxRecDepth 12000 in
theorem data (p : Bool) :
    (entry (index p)).count=2 ∧
    table (index p)=[0x1001,0x16de,0xde001,0xde61e] ∧
    (entry (index p)).panel.meter=11 ∧
    (entry (index p)).panel.y=(entry (index (!p))).panel.x ∧
    Bend.allowed (entry (index p)).panel.y (entry (index (!p))).panel.x := by
  unfold Bend.allowed
  cases p <;> decide +kernel

theorem pair (p x y : Bool) : available (index p) [x,y] 0 := by
  rw [available,(data p).1,(data p).2.1]
  let d : ℕ := if x then (if y then 0xde61e else 0x16de) else
    (if y then 0xde001 else 0x1001)
  refine ⟨d,by cases x <;> cases y <;> decide,?_⟩
  have a : permits (d%4096) [x] := by cases x <;> cases y <;> decide
  have b : permits (d/4096%4096) [y] := by cases x <;> cases y <;> decide
  have c : bid (d%4096) [x]+(bid (d/4096%4096) [y]+0)=0 := by
    cases x <;> cases y <;> decide
  rw [← c]
  exact .cons (by simp) a (.cons (by simp) b .nil)

theorem finish {M Z : ℕ} (p : Bool) {f : Flags} (lo : 3 ≤ f.length)
    (hi : f.length ≤ Z+3) (k : 11 ≤ M) :
    Dense.Stock M Z (index p) (index (!p)) f 11 := by
  match f with
  | [] | [_] => simp at lo
  | x::y::t =>
    simp only [List.length_cons] at lo hi
    have e : t ≠ [] := by rw [← List.length_pos_iff]; omega
    let c : Call := ⟨index p,[x,y],t,0,0,pair p x y,e⟩
    have v : c.amount = 11 := by
      change (entry (index p)).panel.meter+0+0 = _
      rw [(data p).2.2.1]
    have h : Dense.Ordinary M Z c (index (!p)) := by
      refine ⟨old p,old _,v.le.trans k,by change 2 ≤ 27; decide,?_,?_,Nat.zero_le _⟩
      · change t.length ≤ _
        omega
      refine ⟨(data p).2.2.2.2,e,?_⟩
      change (entry (index p)).panel.y < (entry (index (!p))).panel.x → _
      rw [(data p).2.2.2.1]
      simp
    rw [← v]
    exact .one h

end Bare
end Detour.Library

end HP3D.Profile.Runs.Strip
