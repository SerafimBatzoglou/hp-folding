module

public import CubicHP.Clear

/-! A clear center has four black neighbors, each belonging to it alone.
    All conclusions refer to the given fold of the word. -/
@[expose] public section
namespace CubicHP

def sides (n : Site) := (dirs.erase n).erase (-n)

theorem mem_sides {n t : Site} : t ∈ sides n ↔ Across n t := by
  simp only [sides,Finset.mem_erase]
  exact ⟨fun ⟨a,b,c⟩ => ⟨c,b,a⟩,fun a => ⟨a.opp,a.ne,a.unit⟩⟩

theorem sides_card {n : Site} (h : n ∈ dirs) : (sides n).card = 4 := by
  have ok : -n ∈ dirs.erase n := Finset.mem_erase.mpr ⟨(dir_ne_neg h).symm,dir_neg h⟩
  rw [sides,Finset.card_erase_of_mem ok,Finset.card_erase_of_mem h,six]

namespace Spell
open Fold
variable {g m B k : ℕ} {ss : List Strand} {f : Fold (word g m ss)}
  {x n t v y z : Site} {i j : Idx (word g m ss)}

def Black (f : Fold (word g m ss)) (x : Site) :=
  ∃ i, f.pos i = x ∧ i.val % 2 = black ss

theorem black_pos : Black f (f.pos i) ↔ i.val % 2 = black ss := by
  constructor
  · rintro ⟨k,eq,h⟩
    rwa [f.unique eq] at h
  · exact fun h => ⟨i,rfl,h⟩

theorem White.adjacent (w : White f x) (u : Adj x y) (o : f.Occupied y) : Black f y := by
  obtain ⟨i,rfl,p⟩ := w
  obtain ⟨j,_,rfl⟩ := o
  have := f.adj_parity u
  have := black_bound ss
  exact black_pos.mpr (by omega)

theorem Black.adjacent (b : Black f x) (u : Adj x y) (o : f.Occupied y) : White f y := by
  obtain ⟨i,rfl,p⟩ := b
  obtain ⟨j,_,rfl⟩ := o
  have := f.adj_parity u
  exact white_pos.mpr (by omega)

theorem face_leaf (h : Roles B ss) (a : f.Three x n) (c : f.Clean 4 x)
    (eq : f.pos j = x + -n) : j ∈ leaves g m ss ↔ Black f x := by
  obtain ⟨u,_,rfl⟩ := a.1.occ
  obtain ⟨_,k,_,b,_,_,mid,_,e,_⟩ := a.triple (syntax_word ..) c
  have v := f.unique (eq.trans e.symm)
  subst j
  exact (leaf_iff h mid b).trans black_pos.symm

theorem owner_of_step (h : Roles B ss) (a : f.Three x n) (c : f.Clean 5 x)
    (eq : f.pos i = x + -n) (tr : Across n t) (ctr : Center f (x+t)) :
    ∃ j ∈ owners f i, f.pos j = f.pos i + t := by
  have d := a.shift (syntax_word ..) c.weaken tr
  obtain ⟨j,_,ej⟩ := d.2.1
  have e : f.pos j = f.pos i + t := by rw [eq,ej,add_right_comm x t]
  exact ⟨j,mem_owners.mpr ⟨(face_hub h d (c.move tr.unit) ej).mpr ctr,
    by rw [e]; exact adj_add tr.unit _⟩,e⟩

theorem only_center (h : Roles B ss) (a : f.Three x n) (b : Black f x) (c : Clear f 5 x)
    (tr : Across n t) (ctr : Center f (x+t)) (u : Across n v) (alt : Center f (x+v)) :
    t = v := by
  obtain ⟨i,_,eq⟩ := a.2.1
  have leaf := (face_leaf h a c.ready.clean.weaken eq).mpr b
  have out : i ∉ overlap f := by
    intro hi
    apply c.single _ hi
    rw [eq]
    exact box_mono (adj_box (adj_add (dir_neg a.1.unit) x)) (by decide)
  obtain ⟨p,hp,ep⟩ := owner_of_step h a c.ready.clean eq tr ctr
  obtain ⟨q,hq,eq'⟩ := owner_of_step h a c.ready.clean eq u alt
  obtain rfl := owner_unique leaf out hp hq
  exact add_left_cancel (ep.symm.trans eq')

structure Cross (f : Fold (word g m ss)) (x n : Site) : Prop where
  face : f.Three x n
  center : Center f x
  leaf : ∀ t, Across n t → f.Three (x+t) n ∧ Black f (x+t)
  unique : ∀ t, Across n t → ∀ v, Across n v → Center f (x+t+v) → v = -t

theorem cross (h : Roles B ss) (a : f.Three x n) (p : Center f x) (c : Clear f 6 x) :
    Cross f x n := by
  have leaf (t : Site) (tr : Across n t) : f.Three (x+t) n ∧ Black f (x+t) := by
    have b := a.shift (syntax_word ..) c.ready.clean.weaken tr
    exact ⟨b,p.1.adjacent (adj_add tr.unit x) b.1.occ⟩
  refine ⟨a,p,leaf,?_⟩
  intro t tr v u ctr
  obtain ⟨d,col⟩ := leaf t tr
  exact only_center h d col (c.move tr.unit) u ctr tr.flip (by rw [add_neg_cancel_right]; exact p)

theorem Cross.four (p : Cross f x n) :
    ((sides n).image (x + ·)).card = 4 ∧
    ∀ y ∈ (sides n).image (x + ·), Black f y ∧
      ∀ v, Across n v → Center f (y+v) → y+v = x := by
  refine ⟨by rw [Finset.card_image_of_injective _ (add_right_injective _),sides_card p.face.1.unit],?_⟩
  intro y hy
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hy
  have tr := mem_sides.mp ht
  exact ⟨(p.leaf t tr).2,fun v hv ctr => by rw [p.unique t tr v hv ctr,add_neg_cancel_right]⟩

theorem Cross.next (p : Cross f x n) (h : Roles B ss) (c : Clear f (50*B+130) x)
    (w : f.Width x n k) :
    Cross f (acrossGate x n k) (-n) ∧ Cross f (onward x n k) n := by
  obtain ⟨d,range,obs,b,e⟩ := persistence h p.face c.ready
  obtain rfl := w.unique obs
  have far : f.Three (acrossGate x n k) (-n) := by
    rcases range with rfl|rfl
    · exact w.next_triple
    · exact w.two_end
  have u := far.reverse
  rw [neg_neg] at u
  have l : acrossGate x n k ∈ box 14 x := by
    rcases range with rfl|rfl
    · exact box_mono (r := 4) (hop_step (x := x) p.face.1.unit) (by decide)
    · exact across_two_near _ p.face.1.unit
  exact ⟨cross h far (b.mp p.center) (c.near l),
    cross h (by rw [onward,back,neg_neg]; exact u) (e.mp p.center) (c.near (onward_near p.face.1.unit range))⟩

end Spell
end CubicHP
