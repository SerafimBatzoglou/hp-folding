module

public import CubicHP.Seat

/-! The pivot of an exchange must be one of any two distinct data
    leaves tracked at this level. Neither supply visit can read four. -/
@[expose] public section
namespace CubicHP
open Spell
variable {g m n B d : ℕ} {ss : List Strand} {ds : List ℕ} {gs : List Gate}
  {z : Row B gs ds} {f : Fold (word g m ss)} {i j k x y : Idx (word g m ss)}
  {t v a b : Site} {rev rev' : Bool}

theorem Spell.Spoke.no_four (u : Spoke f i j) (occ : Occurs i n ⟨false,ds⟩ d)
    (c : Clear f 81 (f.pos j)) (range : ∀ q ∈ ds, q ≤ 2)
    (route : Transit f (inTip f j+a) 4 b) (eq : f.pos i = f.pos j+a) : False := by
  have r : f.Ready 80 (f.pos i) := c.ready.near (adj_box u.adj)
  have bound : ∀ q ∈ ds, q ≤ 4 := fun q h => (range q h).trans (by decide)
  obtain ⟨_,_,q,_,read,_,go⟩ := occ.travel r bound false
  have lo := range q (List.mem_of_getElem? read)
  change Transit f (outTip f i) q _ at go
  rw [outTip,eq,u.dir,add_right_comm] at go
  have := (route.unique go).1
  omega

theorem Row.Frame.pivot_mem (p : z.Frame f n i j k) (role : Roles B ss)
    (range : ∀ q ∈ ds, q ≤ 2) (h : Pivot f (inTip f j) (-axisAt f j) a b) :
    ∃ l ∈ vacant f i j k, f.pos l = f.pos j+a := by
  obtain ⟨l,mem,eq⟩ := p.sideMiddle role h.first
  refine ⟨l,mem_vacant.mpr ⟨?_,?_,Finset.mem_filter.mp mem⟩,eq⟩
  · rintro rfl
    exact p.thirdSide.no_four p.thirdAt p.clear.weaken range h.route eq
  · rintro rfl
    exact p.firstSide.no_four p.firstAt p.clear.weaken range h.route eq

namespace Graph
variable {g M w : ℕ} {G : Graph g} {name : Vertex → Name M w} {e : Fin g}
  {z : G.SupplyRow name e} {f : Fold (G.word name)} {i j k x y : Idx (G.word name)}

theorem IsData.separate (h : G.IsData name x)
    (s : Occurs i (2*g+e.val) (G.acStrand name e) d) : x ≠ i := by
  rintro rfl
  obtain ⟨side,r,_,u⟩ := h
  have eq := (u.unique s).1
  cases side <;> simp only [dataIndex] at eq <;> omega

theorem IsData.leaf (h : G.IsData name x) : x ∈ leaves g (K w*M) (G.strands name) := by
  obtain ⟨side,r,_,u⟩ := h
  obtain ⟨_,_,_,_,d,_⟩ := u
  refine d.roster_iff.mpr ⟨rfl,even_span _ ?_⟩
  intro q hq
  have mem : q ∈ (G.dataStrand name side r).gates :=
    by rw [d.gates]; exact List.mem_append_left _ hq
  have := data_range _ _ _ q mem
  omega

theorem IsData.vacant (h : G.IsData name x) (r : Seat f j x rev t)
    (p : z.Frame f (2*g+e.val) i j k) : x ∈ CubicHP.vacant f i j k :=
  mem_vacant.mpr ⟨h.separate p.thirdAt,h.separate p.firstAt,h.leaf,r.adj⟩

theorem Station.pivot {l : ℕ} (node : G.Station name f e l j) (pos : 0 < w)
    (dx : G.IsData name x) (dy : G.IsData name y) (rx : Seat f j x rev t)
    (ry : Seat f j y rev' v) (ne : x ≠ y)
    (h : Pivot f (inTip f j) (-axisAt f j) a b) : a = t ∨ a = v := by
  obtain ⟨z,_,i,k,p,_⟩ := node
  have role := G.roles name pos
  have range : ∀ q ∈ (G.acStrand name e).gates, q ≤ 2 := by
    intro q hq
    have := supply_range [] (G.plan name e) (by simp) (fun _ h => gate_width h) q hq
    omega
  obtain ⟨l,mem,eq⟩ := p.pivot_mem role range h
  have sub : ({x,y} : Finset (Idx (G.word name))) ⊆ vacant f i j k := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl|r
    · exact dx.vacant rx p
    · obtain rfl := Finset.mem_singleton.mp r
      exact dy.vacant ry p
  have full := Finset.eq_of_subset_of_card_le sub
    (by rw [Finset.card_pair ne]; exact (p.two role).le)
  have choice : l ∈ ({x,y} : Finset (Idx (G.word name))) := full.symm ▸ mem
  rcases Finset.mem_insert.mp choice with rfl|r
  · exact .inl (add_left_cancel (eq.symm.trans rx.atMiddle))
  · obtain rfl := Finset.mem_singleton.mp r
    exact .inr (add_left_cancel (eq.symm.trans ry.atMiddle))

end Graph
end CubicHP
