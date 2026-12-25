module
public import TriAPX.FaceField

/-! Each contact gives a finitely supported face potential. At an
interior word index its jumps depend only on the backbone. -/
@[expose] public section
namespace TriAPX.Fold
open Finset
variable {w : Word} (f : Fold w) {a b : Edge w} {s : ℕ} {j : Idx w}

def surround (s : ℕ) := (univ : Finset (Idx w)).biUnion fun j => square (f.pos j) s

def potential (e : Edge w) : FaceField :=
  if h : e ∈ f.contacts then (f.loop e h).wind.face else fun _ _ => 0

def backbone (j : Idx w) (q : Ray) : ℤ :=
  (if move (f.pos j) q = f.pos (nextIdx j) then 1 else 0) -
  (if move (f.pos j) q = f.pos (prev j) then 1 else 0)

theorem travels (a : Edge w) (z : Site) (q : Ray) :
    f.potential a z q = f.potential a (move z q) (before (opp q)) := by
  unfold potential
  split
  · exact Flow.transport _ _ _
  rfl

theorem unvisited {z : Site} (off : ∀ j, f.pos j ≠ z) (a : Edge w) (q : Ray) :
    jumpAt (f.potential a) z q = 0 := by
  unfold jumpAt potential
  split
  · rename_i ha
    rw [Flow.jump]
    exact (f.loop a ha).off (fun i _ => off i) _
  exact sub_self _

theorem inner_jump (ha : a ∈ f.contacts) (l : a.1 < j) (r : j < a.2) (q : Ray) :
    jumpAt (f.potential a) (f.pos j) q = f.backbone j q := by
  have h : j ∈ (f.loop a ha).span := mem_Icc.mpr ⟨l.le,r.le⟩
  rw [jumpAt,potential,dite_eq_left ha,Flow.jump,(f.loop a ha).turn h]
  rw [Arc.after,Arc.prior,ite_eq_right (show j ≠ (f.loop a ha).hi from r.ne),
    ite_eq_right (show j ≠ (f.loop a ha).lo from l.ne'),backbone]

theorem distinct_values (ha : a ∈ f.contacts) (hb : b ∈ f.contacts)
    (pg : f.page a ≠ f.page b)
    (la : a.1 < j) (ra : j < a.2) (lb : b.1 < j) (rb : j < b.2) :
    ∃ q, f.potential a (f.pos j) q ≠ f.potential b (f.pos j) q := by
  have h : j ∈ (f.loop a ha).span := mem_Icc.mpr ⟨la.le,ra.le⟩
  have k : j ∈ (f.loop b hb).span := mem_Icc.mpr ⟨lb.le,rb.le⟩
  have eq : (f.loop a ha).after j = (f.loop b hb).after j := by
    rw [Arc.after,Arc.after,ite_eq_right (show j ≠ (f.loop a ha).hi from ra.ne),
      ite_eq_right (show j ≠ (f.loop b hb).hi from rb.ne)]
  obtain ⟨q,hq⟩ := ((f.loop a ha).next h).ray
  refine ⟨q,?_⟩
  rw [potential,potential,dite_eq_left ha,dite_eq_left hb]
  intro same
  have v := (f.loop a ha).left_eq hq
  rw [eq] at hq
  have u := (f.loop b hb).left_eq hq
  rw [Arc.left_constant _ h] at v
  rw [Arc.left_constant _ k] at u
  apply pg
  rw [page,page,dite_eq_left ha,dite_eq_left hb,Arc.page,Arc.page,v,u,same]

variable (tail : Tailed w s)
include tail

theorem vanishes {z : Site} (hz : z ∉ f.surround s) (a : Edge w) (q : Ray) :
    f.potential a z q = 0 := by
  unfold potential
  split
  · rename_i ha
    obtain ⟨u,v,_⟩ := (f.mem_contacts (i := a.1) (j := a.2)).mp ha
    have d := tail.width _ (mem_hs.mpr u) _ (mem_hs.mpr v)
    exact ((f.loop a ha).confined d).out
      (fun h => hz (mem_biUnion.mpr ⟨a.1,mem_univ _,h⟩)) q
  rfl

theorem external_zero (out : j < a.1 ∨ a.2 < j) (q : Ray) :
    f.potential a (f.pos j) q = 0 := by
  unfold potential
  split
  · rename_i ha
    obtain ⟨u,v,_⟩ := (f.mem_contacts (i := a.1) (j := a.2)).mp ha
    have d := tail.width _ (mem_hs.mpr u) _ (mem_hs.mpr v)
    rcases out with l|r
    · exact (f.loop a ha).left_tail d (tail.left _ (mem_hs.mpr u)) l q
    exact (f.loop a ha).right_tail d (tail.right _ (mem_hs.mpr v)) r q
  rfl

theorem external_jump (out : j < a.1 ∨ a.2 < j) (q : Ray) :
    jumpAt (f.potential a) (f.pos j) q = 0 := by
  rw [jumpAt,f.external_zero tail out,f.external_zero tail out,sub_self]

end TriAPX.Fold
