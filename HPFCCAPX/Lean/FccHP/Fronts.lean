module

public import FccHP.Alignment

/-! The alignment theorem stated for H sites with one or five opposite
neighbors, including actual charts on the common axial direction. -/
@[expose] public section
namespace FccHP
variable {d e x y v p q : Site} {R T : ℕ}

theorem Frame.invert (h : Frame d v p q) : Frame (-d) v (p-d) (q-d) := by
  refine ⟨dir_neg h.normal,h.axis,h.shifted,h.exchange.shifted,?_,?_,?_,?_,?_,?_⟩
  · rw [show p-d-v = p-(d+v) by abel]
    exact h.opposite
  · rw [show q-d-v = q-(d+v) by abel]
    exact h.exchange.opposite
  · rw [show p-d+(q-d) = p+q-d-d by abel,h.sum]; abel
  · rw [touch_sub]; exact h.separate
  · intro a
    rcases a with l|l
    · exact h.orth' (.inl (by rw [l,neg_neg]))
    · apply h.orth'
      right
      rw [Adj,show -v-d = -(v- -d) by abel]
      exact dir_neg l
  · intro a
    rcases a with l|l
    · exact h.orth (.inl (neg_inj.mp l))
    · apply h.orth
      right
      rw [Adj,show v-d = -(-v- -d) by abel]
      exact dir_neg l

namespace Fold
variable {w : Word} {f : Fold w}

def BendSite (f : Fold w) (x : Site) :=
  x ∈ f.black ∧ ((f.opps x).card = 1 ∨ (f.opps x).card = 5)

theorem BendSite.edge (a : f.BendSite x) (c : f.Clean 3 x) :
    ∃ d ∈ dirs, f.BendAt d x := by
  have l := a.2
  obtain ⟨t,o⟩ := Finset.card_pos.mp (show 0 < (f.opps x).card by omega)
  obtain ⟨u,m,h⟩ := c.clear.types o
  have e := mark_adj m
  refine ⟨u-x,e,a.1,?_⟩
  rw [show x+(u-x) = u by abel]
  refine ⟨f.marks_subset x m,?_⟩
  rcases h with h|⟨i,j,b,h⟩|h
  · exact .inl h
  · have n : (f.opps x).card = 3 := by rw [h]; simp [Adj.ne b.ya,Adj.ne b.yb,Adj.ne b.ab]
    omega
  · exact .inr (((c.shift (s := 2) (adj_box e)).clear.bend c.clear (adj_symm e)).mpr h)

theorem BendAt.site (a : f.BendAt d x) (c : f.Clean 3 x) : f.BendSite x := by
  refine ⟨a.1,?_⟩
  have e := (f.mem_opps.mp a.2.1).1
  rcases a.2.2 with l|l
  · exact .inl (by rw [l,Finset.card_singleton])
  · have g := (c.shift (s := 2) (adj_box e)).clear
    exact .inr (by rw [(g.bend c.clear (adj_symm e)).mp l,fan_card e])

theorem Aligned.charts (h : f.Aligned R T d x) (le : R ≤ T)
    (a : Frame d v p q) (near : y ∈ box R x)
    (by' : y ∈ f.black) (o : (f.opps y).Nonempty) :
    ∃ e s t j k, (e = d ∨ e = -d) ∧ Frame e v s t ∧ f.Chart y e v s t T j k := by
  obtain ⟨z,g⟩ := o
  obtain ⟨e,i,b⟩ := h _ near _ g
  have frame : ∃ s t, Frame e v s t := by
    rcases i with rfl|rfl
    · exact ⟨_,_,a⟩
    · exact ⟨_,_,a.invert⟩
  obtain ⟨s,t,r⟩ := frame
  obtain ⟨j,k,m⟩ := b.chart (n := T) r (.start (box_mono near (by omega))) by'
    (fun _ z => box_mono (box_add near z) (by omega))
  exact ⟨e,s,t,j,k,i,r,m⟩

/-- One exceptional set for every orientation. Outside it each bend has
a common normal up to sign for every nearby component and a common
axial direction for all the charts of depth T. -/
theorem fronts (f : Fold w) (R T : ℕ) (le : 6*(R+1) ≤ T) :
    ∃ E : Finset Site,
      E.card * (T+1) ≤ f.bad.card * (200*T+211)^3 * (T+1) +
        288 * ((hs w).card * (12*R+13)) ∧
      ∀ x, f.BendSite x → x ∉ E →
        ∃ d v p q, f.BendAt d x ∧ Frame d v p q ∧ f.Aligned R T d x ∧
          ∀ y ∈ box R x, y ∈ f.black → (f.opps y).Nonempty →
            ∃ e s t j k, (e = d ∨ e = -d) ∧ Frame e v s t ∧ f.Chart y e v s t T j k := by
  refine ⟨f.frontExceptions R T,?_,?_⟩
  · rw [show 200*T+211 = 2*(25*(4*T+4)+5)+1 by omega,
        show 12*R+13 = 2*(6*(R+1))+1 by omega]
    exact f.frontExceptions_bound _ _
  intro z a out
  have c := away_clean (fun i => out (Finset.mem_union_left _ i))
  obtain ⟨d,k,m⟩ := a.edge (c.shrink (by omega))
  obtain ⟨v,p,q,b⟩ := Frame.exists_frame k
  have j := alignment le m out
  exact ⟨d,v,p,q,m,b,j,fun _ near => j.charts (by omega) b near⟩

end Fold
end FccHP
