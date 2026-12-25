module

public import CubicHP.Beside

/-! One search proves coverage for black triples on both data and
    supply. The end obstruction is paid for by the existing seed zone. -/
@[expose] public section
namespace CubicHP
namespace Spell
open Fold

variable {g m B D : ℕ} {ss pre post : List Strand} {s : Strand}
  {l r : List ℕ} {f : Fold (word g m ss)} {i : Idx (word g m ss)}

theorem Address.cover (h : Roles B ss) (d : Address g m ss i.val pre s post l r)
    (pace : Frequent D s.gates) (leaf : i ∈ leaves g m ss)
    (c : f.Ready (50*B+132+16*D) (f.pos i)) : (owners f i).Nonempty := by
  obtain ⟨col,even⟩ := d.roster_iff.mp leaf
  obtain ⟨p,b,split,p0,len,last⟩ := wait_split r
  have le : p.length ≤ D := len.trans_le (pace _ _ d.gates)
  have bound := p0.bound
  have ix := d.index
  have sy := syntax_word g m ss
  rcases last with rfl|⟨q,t,rfl,z,w⟩
  · obtain ⟨k,eq,hk,no⟩ := end_right (g := g) (m := m) d.strand
    rw [d.gates,split,List.append_nil,span_append] at eq
    exact (no (c.joins k hk (f.distance (by omega) (by omega)))).elim
  let a := offset g m pre s + span l
  have ai : i.val = a+2 := ix
  have atp : At (word g m ss) a (p++q::t) := by
    have base := located g m pre s post
    rw [← d.strand,d.gates,split] at base
    exact At.skip l base
  have safe : f.Safe a (a+span p) := by
    intro j lo high
    exact c.index (by omega) (by omega)
  have seg := atp.straight sy p0 safe
  let e : Event g m ss := ⟨pre,s,post,l++p,q,t,d.strand,by rw [d.gates,split,List.append_assoc]⟩
  have eq : e.left.val = a+span p+3 := by
    change offset g m pre s + span (l++p) + 3 = _
    rw [span_append,← Nat.add_assoc]
  have epos : f.hi (a+span p) = f.pos e.left := f.pt_eq eq
  have black_e : e.left.val % 2 = black ss := by
    have := h.origin d.strand col g m
    have := p0.even
    unfold a at eq
    omega
  have hit := seg.stop.start
  rw [epos] at hit
  have near : f.Ready (50*B+101) (f.pos e.left) := c.index (by omega) (by omega)
  have side := event_beside (e := e) (j := e.right) h (.inl ⟨rfl,rfl⟩) z w black_e hit near
  rw [← epos,seg.parallel] at side
  obtain ⟨_,j,_,ij⟩ := sy.capped.neighbors (middle_of_roster leaf).1
  have root : f.hi a = f.pos j := f.pt_eq (by omega)
  have ready : f.Ready (50*B+131+16*p.length) (f.hi a) := by
    rw [root]
    exact c.index (by omega) (by omega)
  have back := (beside_track h seg.forward p0 ready).mpr side
  have mid : f.pos i = f.hi a + -f.axis a := by
    rw [axis,f.pt_eq ai]
    abel
  exact beside_owner h seg.start.start ready.clean.weaken mid back

end Spell
namespace Graph
open Spell
variable {g M w : ℕ} (G : Graph g) (name : Vertex → Name M w)

/-- Search distance at most 4K gates of at most 16 letters each, plus
    the transverse persistence check and the middle-to-terminal step. -/
def coverRadius (w : ℕ) := 164*K w + 132

theorem coverage (pos : 0 < w) (f : Fold (G.word name)) {i : Idx (G.word name)}
    (leaf : i ∈ leaves g (K w*M) (G.strands name))
    (c : f.Ready (coverRadius w) (f.pos i)) : (owners f i).Nonempty := by
  obtain ⟨_,s,_,_,_,d⟩ := locate_middle (middle_of_roster leaf)
  have mem : s ∈ G.strands name := by rw [d.strand]; simp
  have col := (d.roster_iff.mp leaf).1
  exact d.cover (G.roles name pos) (G.frequent name pos mem col) leaf
    (c.weaken (by unfold coverRadius; omega))

theorem missed_zone (pos : 0 < w) (f : Fold (G.word name)) :
    (missed f).image f.pos ⊆ f.seedZone (coverRadius w) := by
  intro x h
  obtain ⟨i,a,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨leaf,e⟩ := Finset.mem_filter.mp a
  by_contra out
  have u := G.coverage name pos f leaf (Fold.ready_away (G.syntax_word name).capped out)
  exact (Finset.card_pos.mpr u).ne' e

theorem missed_bound (pos : 0 < w) (f : Fold (G.word name)) :
    (missed f).card ≤ (f.deficit+12*g)*(2*coverRadius w+1)^3 := by
  have sub := Finset.card_le_card (G.missed_zone name pos f)
  have eq := Finset.card_image_of_injective (missed f) f.unique
  exact eq.ge.trans (sub.trans (G.zone name f _))

theorem multiple_bound (pos : 0 < w) (f : Fold (G.word name)) :
    (overlap f).card ≤ (f.deficit+12*g)*(2*coverRadius w+1)^3 :=
  (G.overlap_bound name pos f).trans (G.missed_bound name pos f)

end Graph
end CubicHP
