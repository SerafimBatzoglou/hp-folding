module

public import CubicHP.Wait

/-! Transport of a neighboring center along an actual gate track.
    The lane displacement is kept fixed, including at the final level. -/
@[expose] public section
namespace CubicHP
open Fold

theorem onward_near {x n : Site} (hn : n ∈ dirs) {k : ℕ} (q : k = 0 ∨ k = 2) :
    onward x n k ∈ box 16 x := by
  have u : acrossGate x n k ∈ box 14 x := by
    rcases q with rfl|rfl
    · exact box_mono (r := 4) (s := 14) (hop_step (x := x) hn) (by decide)
    · exact across_two_near _ hn
  rw [onward,back,neg_neg]
  have d (y : Site) := adj_box (adj_add hn y)
  exact box_add (r := 15) (s := 1) (box_add (r := 14) (s := 1) u (d (acrossGate x n k))) (d (acrossGate x n k+n))

namespace Spell
variable {g m B : ℕ} {ss : List Strand} {f : Fold (word g m ss)}
  {x y n t : Site} {l : List ℕ} {i j : Idx (word g m ss)}

def Beside (f : Fold (word g m ss)) (x n : Site) :=
  ∃ t, Across n t ∧ Center f (x+t)

theorem face_hub (h : Roles B ss) (a : f.Three x n) (c : f.Clean 4 x)
    (eq : f.pos j = x + -n) : j ∈ hubs g m ss ↔ Center f x := by
  obtain ⟨u,_,rfl⟩ := a.1.occ
  obtain ⟨_,k,_,b,_,_,mid,_,e,_⟩ := a.triple (syntax_word ..) c
  have v := f.unique (eq.trans e.symm)
  subst j
  exact hub_iff h mid b

theorem beside_owner (h : Roles B ss) (a : f.Three x n) (c : f.Clean 5 x)
    (eq : f.pos i = x + -n) (p : Beside f x n) : (owners f i).Nonempty := by
  obtain ⟨v,u,d⟩ := p
  have b := a.shift (syntax_word ..) c.weaken u
  obtain ⟨j,_,ej⟩ := b.2.1
  refine ⟨j,mem_owners.mpr ⟨(face_hub h b (c.move u.unit) ej).mpr d,?_⟩⟩
  rw [eq,ej,add_right_comm x v (-n)]
  exact adj_add u.unit _

theorem track_center (h : Roles B ss) (p : f.Track x n l y) (pl : Plain l)
    (c : f.Ready (50*B+131+16*l.length) x) (tr : Across n t) :
    Center f (x+t) ↔ Center f (y+t) := by
  induction p with
  | nil => rfl
  | @cons x n y q l a _ ih =>
    rw [List.length_cons] at c
    have w := a.shift (syntax_word ..) tr
    obtain ⟨k,_,wk,_,e⟩ := persistence h w.start (c.move tr.unit)
    obtain rfl := w.unique wk
    rw [onward_slide] at e
    have b : Plain l := fun u hu => pl u (List.mem_cons_of_mem q hu)
    have d := onward_near (x := x) a.width.start.1.unit (pl q (by simp))
    exact e.trans (ih b (c.near d) tr)

theorem beside_track (h : Roles B ss) (p : f.Track x n l y) (pl : Plain l)
    (c : f.Ready (50*B+131+16*l.length) x) :
    Beside f x n ↔ Beside f y n := by
  constructor
  · rintro ⟨v,u,b⟩
    exact ⟨v,u,(track_center h p pl c u).mp b⟩
  · rintro ⟨v,u,b⟩
    exact ⟨v,u,(track_center h p pl c u).mpr b⟩

/-- The intermediate lane of a data switch is a center. -/
theorem pivot_center (h : Roles B ss) (p : f.Width (f.pos i) n 2)
    (col : i.val % 2 = black ss) (c : f.Ready 51 (f.pos i))
    {v : Site} (a : Across n t) (b : Across n v)
    (bond : f.Paired (hop (f.pos i) n+n+t) (hop (f.pos i) n+n+t+v)) :
    Center f (f.pos i+t) := by
  have w := p.shift (syntax_word ..) c.clean.weaken a
  have r : f.Ready 50 (f.pos i+t) := c.move a.unit
  have white : White f (f.pos i+t) := by
    obtain ⟨j,_,e⟩ := w.start.1.occ
    refine ⟨j,e,?_⟩
    rw [← col]
    exact f.adj_parity (by rw [e]; exact adj_symm (adj_add a.unit _))
  have inner : f.Lateral (hop (f.pos i+t) n+n) n := by
    rw [hop_slide,add_right_comm _ t n]
    exact ⟨v,b,bond⟩
  have clean : f.Ready 5 (hop (f.pos i+t) n) := r.near (hop_step p.start.1.unit)
  have out := w.inner_faces.1.parallel_pair (syntax_word ..) (clean.clean.move p.start.1.unit) inner
  rw [add_neg_cancel_right] at out
  have d := out.neg
  rw [neg_neg] at d
  exact lateral_center h w r white d

theorem event_beside (h : Roles B ss) {e : Event g m ss} (d : Directed e i j)
    (nonzero : e.q ≠ 0) (nontwo : e.q ≠ 2) (col : i.val % 2 = black ss)
    (a : f.Three (f.pos i) n) (c : f.Ready (50*B+101) (f.pos i)) :
    Beside f (f.pos i) n := by
  have p := forced (syntax_word ..) d.program.2 a c.weaken (widths h a c)
  rcases e.range h with u|u|u|u
  · contradiction
  · obtain ⟨_,_,t,b,eq,_⟩ := p.2.1 u
    have ne := f.adj_parity (i := i) (j := j) (by rw [eq]; exact adj_add b.unit _)
    exact ⟨t,b,by rw [← eq]; exact d.reverse.center.mpr ⟨by omega,(e.one_interval h u).1⟩⟩
  · contradiction
  · obtain ⟨w,_,t,_,tr,tv,_,b,_⟩ := p.2.2.2 u
    exact ⟨t,tr,pivot_center h w col c.weaken tr tv b.turn₂⟩

end Spell
end CubicHP
