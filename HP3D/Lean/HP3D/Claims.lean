module

public import HP3D.ZeroPrice

/-! Reserve even unused exterior spares for their paired owner. Center claims remain exactly the actual jobs. -/
@[expose] public section
namespace HP3D.Lower.Patch
open Grid FccHP Finset
open scoped Classical
noncomputable section

open Slide Mode Tier
namespace Swap
variable {s : Slide} {a : Gaps} {r k l i j : ℕ} {x u : ℤ} {t : Tier} {q : Token}

variable (h : r+s.len ≤ a.length)

def claim (k i : ℕ) (q : Token) : Prop :=
  if q.2 = center then (Endcap.chart h k i).has (pathAt s k i) q
  else ∃ n, (Endcap.row h k).owner n = i ∧ (Endcap.row h k).Wants (pathAt s k) n q

theorem exterior (v : q.2 ≠ center) : claim h k i q ↔
    ∃ n, (Endcap.row h k).owner n = i ∧ (Endcap.row h k).Wants (pathAt s k) n q := by
  rw [claim,ite_eq_right v]

theorem original (hk : k ≤ s.last) (d : i ≤ s.size k)
    (e : (Endcap.chart h k i).has (pathAt s k i) q) : claim h k i q := by
  by_cases b : q.2 = center
  · rwa [claim,ite_eq_left b]
  rw [exterior h b]
  rcases (Endcap.allowed h).stock e with g|⟨_,rfl⟩
  · rw [← (Endcap.board h).size h hk] at d
    obtain ⟨n,_,a,w⟩ := Line.regroup (path_linear s k) d g
    exact ⟨n,a,w⟩
  exact (b rfl).elim

theorem unique (hk : k ≤ s.last) (hl : l ≤ s.last) (e : color k = color l)
    (d : i ≤ s.size k) (g : j ≤ s.size l) (v : claim h k i q) (w : claim h l j q) :
    k = l ∧ i = j := by
  unfold claim at v w
  split at v
  next b =>
    rw [ite_eq_left b] at w
    exact (Endcap.legal h).unique k hk l hl e i d j g q v w
  next b =>
    rw [ite_eq_right b] at w
    obtain ⟨m,x,y⟩ := v
    obtain ⟨n,z,u⟩ := w
    obtain ⟨rfl,rfl⟩ := (Endcap.board h).different hk hl e y u
    exact ⟨rfl,x.symm.trans z⟩

theorem bounds (hk : k ≤ s.last) (d : i ≤ s.size k) (v : claim h k i q) :
    Allowed s k q := by
  unfold claim at v
  split at v
  · exact (Endcap.legal h).bounds k hk i d q v
  obtain ⟨_,_,e⟩ := v
  exact (Endcap.board h).in_room h hk e

theorem inject (e : color k = color l) (v : pathAt s k i = pathAt s l j) :
    k = l ∧ i = j := by
  apply Board.inject_dest (s:=s) e
  simp only [Board.destTok,v]

theorem unchanged {b : Job} (n : b ≠ .two .save) (v : (Endcap.row h k).job i = b) :
    Endcap.chart h k i = b := by
  have d : ¬Endcap.changes h k i :=
    fun p => n (v.symm.trans ((Endcap.allowed h).source _ _ p))
  rw [Endcap.chart,Board.updated,alter,ite_eq_right d]
  exact v

theorem clear (e : color k = color l) (w : (Endcap.row h k).job i = .two .skip)
    (m : claim h l j (pathAt s k i,center)) :
    Endcap.changes h l j ∧ pathAt s k i = pathAt s l j+(0,1) := by
  rw [claim,ite_eq_left rfl] at m
  rcases (Endcap.allowed h).stock m with t|⟨v,d⟩
  · exact ((Endcap.board h).bare w e t).elim
  exact ⟨v,congrArg Prod.fst d⟩

end Swap
end
end HP3D.Lower.Patch
