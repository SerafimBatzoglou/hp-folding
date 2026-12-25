module

public import CubicHP.Centers

/-! Section 5. A white return remains a white return in the same
    transverse lane across every physical gate. -/
@[expose] public section
namespace CubicHP

theorem across_two_back (x n : Site) : acrossGate (acrossGate x n 2) (-n) 2 = x := by
  simp only [acrossGate,hop]
  abel

theorem across_two_near (x : Site) {n : Site} (a : n ∈ dirs) :
    acrossGate x n 2 ∈ box 14 x := by
  have d (y : Site) := box_add (hop_step (x := y) a) (adj_box (adj_add a (hop y n)))
  have e := box_add (d x) (d (hop x n+n))
  exact box_add (r := 10) (s := 4) e (hop_step (x := hop (hop x n+n) n+n) a)

theorem level_fourteen {n : Site} (h : n ∈ dirs) (x : Site) :
    level (acrossGate x n 2) % 2 = level x % 2 := by
  have unit : ∀ v ∈ dirs, level v = 1 ∨ level v = -1 := by decide
  have a := unit n h
  simp only [acrossGate,hop,level,Prod.fst_add,Prod.snd_add] at a ⊢
  omega

theorem Fold.Width.reverse_two {w : Word} {f : Fold w} {x n : Site}
    (p : f.Width x n 2) : f.Width (acrossGate x n 2) (-n) 2 := by
  refine ⟨p.two_end,?_⟩
  rw [far_hop,neg_neg]
  have u := p.second_double.reverse
  rw [neg_neg] at u
  refine .double u ?_
  have e : deeper (inner x n+n) n = hop x n+n := by
    rw [deeper,add_neg_cancel_right,inner,hop_back]
  rw [e]
  refine .double p.inner_faces.1 ?_
  rw [deeper,add_neg_cancel_right,hop_back]
  exact .triple p.start

namespace Spell
open Fold
variable {g m B : ℕ} {ss : List Strand} {f : Fold (word g m ss)} {x n : Site}

theorem White.far (w : White f x) (a : f.Width x n 2) :
    White f (acrossGate x n 2) := by
  obtain ⟨i,rfl,c⟩ := w
  obtain ⟨j,_,e⟩ := a.two_end.1.occ
  have eq := (f.parity j i).mp (by rw [e]; exact level_fourteen a.start.1.unit _)
  exact ⟨j,e,by rwa [eq]⟩

/-- If a white lane goes straight it preserves center membership.
    Every other white departure is a supply return on an outer pair. -/
theorem white_action (h : Roles B ss) (a : f.Width x n 2) (c : f.Ready 50 x)
    (w : White f x) :
    ((Center f x ↔ Center f (acrossGate x n 2)) ∧ f.Paired (hop x n) (hop x n+n)) ∨
    (Center f x ∧ f.Lateral (hop x n) n) := by
  obtain ⟨e,i,j,d,rfl⟩ := directed_at a.start c.weaken
  have p := forced (syntax_word ..) d.program.2 a.start c (.inr a)
  have wi := white_pos.mp w
  rcases e.range h with z|z|z|z
  · have := a.unique (p.1 z).1
    omega
  · obtain ⟨_,_,t,at',_,pair⟩ := p.2.1 z
    exact .inr ⟨d.center.mpr ⟨wi,(e.one_interval h z).1⟩,t,at',pair⟩
  · obtain ⟨⟨_,eq,_⟩,p1,_⟩ := p.2.2.1 z
    exact .inl ⟨by rw [← eq]; exact d.same (.inr z),p1⟩
  · exact (wi (d.black h z)).elim

theorem lateral_center (h : Roles B ss) (a : f.Width x n 2) (c : f.Ready 50 x)
    (w : White f x) (p : f.Lateral (hop x n) n) : Center f x := by
  rcases white_action h a c w with ⟨_,b⟩|⟨b,_⟩
  · exact ((p.block b).1 rfl).elim
  · exact b

theorem center_next (h : Roles B ss) (a : f.Width x n 2) (c : f.Ready (50*B+116) x)
    (p : Center f x) : Center f (acrossGate x n 2) := by
  rcases white_action h a c.weaken p.1 with ⟨eq,_⟩|⟨_,l⟩
  · exact eq.mp p
  · exact lateral_center h a.reverse_two (c.near (across_two_near _ a.start.1.unit))
      (p.1.far a) (outer_persist h a c p.1 l)

theorem center_two (h : Roles B ss) (a : f.Width x n 2) (c : f.Ready (50*B+130) x) :
    Center f x ↔ Center f (acrossGate x n 2) := by
  refine ⟨center_next h a c.weaken,?_⟩
  intro p
  have v := center_next h a.reverse_two (c.near (across_two_near _ a.start.1.unit)) p
  rwa [across_two_back] at v

/-- On the far triple the center is detected both at the arrival
    terminal and at its other end, ready for the next comparison. -/
theorem persistence (h : Roles B ss) (a : f.Three x n) (c : f.Ready (50*B+130) x) :
    ∃ k, (k = 0 ∨ k = 2) ∧ f.Width x n k ∧
      (Center f x ↔ Center f (acrossGate x n k)) ∧ (Center f x ↔ Center f (onward x n k)) := by
  rcases widths h a c.weaken with z|z
  · have b := zero_center z c.weaken h
    have cl : f.Ready 4 (hop x n) := c.near (hop_step a.1.unit)
    exact ⟨0,.inl rfl,z,b,b.trans (across_triple z.next_triple cl.clean)⟩
  · have b := center_two h z c
    have cl : f.Ready 4 (acrossGate x n 2) := c.near (across_two_near _ a.1.unit)
    exact ⟨2,.inr rfl,z,b,b.trans (across_triple z.two_end cl.clean)⟩

end Spell

theorem Graph.persistence {g M w : ℕ} (G : Graph g) (name : Vertex → Name M w) (pos : 0 < w)
    (f : Fold (G.word name)) :
    ∃ Z : Finset Site, Z.card ≤ (f.deficit+12*g)*(200*K w+261)^3 ∧
      ∀ x n, x ∉ Z → f.Three x n → ∃ k, (k = 0 ∨ k = 2) ∧ f.Width x n k ∧
        (Spell.Center f x ↔ Spell.Center f (acrossGate x n k)) ∧
        (Spell.Center f x ↔ Spell.Center f (Fold.onward x n k)) := by
  refine ⟨f.seedZone (50*(2*K w)+130),?_,fun _ _ out a =>
    Spell.persistence (G.roles name pos) a (Fold.ready_away (G.syntax_word name).capped out)⟩
  have z := G.zone name f (50*(2*K w)+130)
  rwa [show 2*(50*(2*K w)+130)+1 = 200*K w+261 by omega] at z

end CubicHP
