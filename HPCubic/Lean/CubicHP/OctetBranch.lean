module

public import CubicHP.OctetPath

/-! Access the retained list directly by a constant primary and
secondary offset. Each of the four choices is compiled once. -/
@[expose] public section
namespace CubicHP.Ratio
open CubicHP.Machine.Stack LocalPlan

namespace Cost.Profile
variable {U : Type} {x : U → Bits} {c : U → Timing} {i j : U → ℕ}

theorem stamp (q : Profile x c) (m : Num x i) (s k : ℕ) :
    Num x (fun w => (c w).stamp (i w) s k) :=
  (q.time ((q.atP m (Num.lit _ s)).add (Num.lit _ k))).sub (q.clock m)

theorem eight (q : Profile x c) (m : Num x i) (e : Num x j) :
    Location x (fun w => Octet.path ((c w).between (i w) 0) ((c w).between (i w) 2)
      ((c w).stamp (i w)) (j w)) := by
  have row (r : Elastic.Route) (l : List (ℕ × ℕ)) :
      Location x (fun w => Elastic.draw r (Octet.read ((c w).stamp (i w)) l) (j w)) := by
    apply elastic r _ e
    intro k
    exact q.stamp m (l[k]?.getD (0,0)).1 (l[k]?.getD (0,0)).2
  have a := q.between m (Num.lit _ 0)
  have b := q.between m (Num.lit _ 2)
  have test := ((Num.lit x 7).cmp a).and ((Num.lit _ 7).cmp b)
  have close := (q.stamp m 2 0).eq ((q.stamp m 1 0).add (Num.lit _ 2))
  apply (test.loc (close.loc (row Elastic.oct0 Elastic.picks0) (row Elastic.oct1 Elastic.picks1))
    (((Num.lit _ 6).cmp b).loc (row Elastic.oct2 Elastic.picks2)
      (row Elastic.oct3 Elastic.picks3))).congr
  intro w
  unfold Octet.path
  split_ifs <;> rfl

end Cost.Profile

namespace Single

noncomputable def eightSingle : Painter := fun c i _ =>
  Octet.path (c.between i 0) (c.between i 2) (c.stamp i)

theorem eight_fast : Fast eightSingle := by
  intro U x c i h j q l _ t
  exact q.eight l t

theorem eight_works : Works .eight eightSingle := by
  intro c z i h g u b e _ p
  obtain ⟨_,k,r⟩ := p
  exact Octet.path_ok (z := z) ⟨g,u,b,e,k⟩ r

theorem eight_solved : Solved .eight := ⟨eightSingle,eight_fast,eight_works⟩

end Single

theorem one_suffices (extra : Single.Solved .extra)
    (doubles : Double.Solved) (circular : CircularWalk) : Target :=
  two_suffice extra Single.eight_solved doubles circular

end CubicHP.Ratio
