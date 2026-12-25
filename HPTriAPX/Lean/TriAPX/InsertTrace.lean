module
public import TriAPX.JoinSupply

/-! Unconditional traces of the generated insert at every anchor
and disk. Only the final placed-disk specialization excludes releases. -/
@[expose] public section
namespace TriAPX.Patch.Single
variable (A : Single) (a : Assignment A.v) {s : ℤ}

theorem fromBack {x : ℤ} {p : Site}
    (h : (A.backPath a).Shows (x-A.serpStart+s) p) :
    (A.insertPath a).Shows (x+s) p := by
  apply Route.Shows.atOffset _ (A.meetsBack a) (A.supplyPathLen a)
  rw [add_sub_right_comm]
  exact h

theorem insertTick {f : Bool} {i : ℕ} (h : i < A.P.count f)
    (l : 0 ≤ s) (r : s ≤ Strip.steps (markLabel A.P.count f i)) :
    (A.insertPath a).Shows (A.rail.tick f i+s) (A.P.markAt f false i s) := by
  rcases lt_or_ge i (A.P.initial f) with g|g
  · obtain ⟨rfl,v,e⟩ := A.rail.supplyEq g
    rw [e]
    exact (A.supplyPathMark a ⟨i,v⟩ l r).keep (A.meetsBack a)
  exact A.fromBack a (A.backMarker a g h l r)

theorem insertMark (b : A.P.anchors.Key) (l : 0 ≤ s)
    (r : s ≤ Strip.steps (A.P.anchors.tag b)) :
    (A.insertPath a).Shows ((A.rail.J.data.pos b : ℤ)-1+s) (A.P.markAt b.1 false b.2 s) := by
  rw [A.rail.reading,add_sub_cancel_right]
  exact A.insertTick a (f := b.1) (i := b.2) b.2.isLt l r

theorem insertDisk (x : A.C.Id) (l : 0 ≤ s) (r : s ≤ (A.C.text x).s) :
    (A.insertPath a).Shows ((A.U.first x : ℤ)+s) ((A.diskRun a x).atTime s) := by
  rcases A.casesOf x with ⟨i,rfl⟩|⟨u,rfl⟩
  · exact (A.supplyPathDisk a i l r).keep (A.meetsBack a)
  exact A.fromBack a (A.backTest a u l r)

theorem insertRetained (x : A.C.Id) (ok : x ∉ A.released a)
    (l : 0 ≤ s) (r : s ≤ (A.C.text x).s) :
    (A.insertPath a).Shows ((A.U.first x : ℤ)+s)
      (((A.pose a).path x (A.U.facing x)).atTime s) := by
  rw [← A.runAt a x ok s]
  exact A.insertDisk a x l r

end TriAPX.Patch.Single
