module

public import FccHP.LooseEnds

/-! Straight exits of the strands in the required word order. -/
@[expose] public section
namespace FccHP.Route
variable {n k L : ℕ} {w : Word} {B : ℤ} {a b x : Site}
variable {W : Fin (n+1) → Word} {S : ∀ i, Strand (W i)}

namespace Room

def toRight (h : Room B x) : Lead B true (endTip x) where
  tip := x
  len := 30*B-x.1
  short := by unfold Room at h; omega
  region p := x.1 ≤ p.1 ∧ p.1 ≤ 30*B ∧ p.2 = x.2
  inside := by
    intro p m
    have e := congrArg Prod.fst m.2.2
    unfold Room at h
    unfold Inside
    omega
  path := (Connect.xline x.1 x.2.1 x.2.2 (30*B) h.2.1).mono
    (fun _ a => ⟨a.1,a.2.1,Prod.ext a.2.2.1 a.2.2.2⟩)

def toLeft (h : Room B x) : Lead B false (endTip x) where
  tip := x
  len := x.1 - -(30*B)
  short := by unfold Room at h; omega
  region p := -(30*B) ≤ p.1 ∧ p.1 ≤ x.1 ∧ p.2 = x.2
  inside := by
    intro p m
    have e := congrArg Prod.fst m.2.2
    unfold Room at h
    unfold Inside
    omega
  path := (Connect.xline (-(30*B)) x.2.1 x.2.2 x.1 (by unfold Room at h; omega)).flip.mono
    (fun _ a => ⟨a.1,a.2.1,Prod.ext a.2.2.1 a.2.2.2⟩)

end Room

namespace Spread
variable (h : Spread B S)
def outgoing (h : Spread B S) (i : Fin n) := (h.small (S i.castSucc).finish_mem).toRight
def incoming (h : Spread B S) (i : Fin n) := (h.small (S i.succ).start_mem).toLeft

theorem ray_sep (i j : Fin n) (u : (h.outgoing i).region x) (v : (h.incoming j).region x) :
    False := by
  have := (h.signs i.castSucc).2
  have := (h.signs j.succ).1
  have l : (S i.castSucc).finish.1 ≤ x.1 := u.1
  have r : x.1 ≤ (S j.succ).start.1 := v.2.1
  omega

theorem leads (h : Spread B S) :
    Leads B (fun i : Fin n => endTip (S i.castSucc).finish)
      (fun i => endTip (S i.succ).start) h.outgoing h.incoming := by
  have a (i) := h.small (S i).finish_mem
  have b (i) := h.small (S i).start_mem
  refine ⟨⟨h.pos,by have := h.count; omega,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · exact fun _ _ e => Fin.castSucc_injective _ (h.right e)
  · exact fun _ _ e => Fin.succ_injective _ (h.left e)
  · exact fun i => ⟨(a i.castSucc).2.2.1,(a i.castSucc).2.2.2.1⟩
  · exact fun i => ⟨(b i.succ).2.2.1,(b i.succ).2.2.2.1⟩
  · exact fun i => (a i.castSucc).2.2.2.2
  · exact fun i => (b i.succ).2.2.2.2
  · exact fun i _ => h.ray_sep i i
  · rintro i j ne x (r|l) (r'|l')
    · have e : (S i.castSucc).finish.2 = (S j.castSucc).finish.2 := r.2.2.symm.trans r'.2.2
      exact ne (Fin.castSucc_injective _ (h.right (by simp [endTip,e])))
    · exact h.ray_sep i j r l'
    · exact h.ray_sep j i r' l
    · have e : (S i.succ).start.2 = (S j.succ).start.2 := l.2.2.symm.trans l'.2.2
      exact ne (Fin.succ_injective _ (h.left (by simp [endTip,e])))

end Spread
end FccHP.Route
