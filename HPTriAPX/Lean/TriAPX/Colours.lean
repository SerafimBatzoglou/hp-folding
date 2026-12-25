module
public import TriAPX.Root

/-! Colour a black site by the starting index of its alternating block.
Outside the H set the colour will never be used. -/
@[expose] public section
namespace TriAPX
open Finset

variable {w : Word} {X : Finset Site} {f : Fold w} {g : Site → Idx w}

def Colours (f : Fold w) (g : Site → Idx w) : Prop :=
  ∀ i ∈ hs w, g (f.pos i) = root w i

theorem Fold.colouring (c : Clean f.ports f.black X) : ∃ g, Colours f g := by
  obtain ⟨x,hx⟩ := c.joined.ne
  obtain ⟨i,_,_⟩ := mem_image.mp (c.sub hx)
  let _ : Nonempty (Idx w) := ⟨i⟩
  exact ⟨fun z => root w (Function.invFun f.pos z),fun j _ =>
     congrArg (root w) (Function.leftInverse_invFun f.avoid j)⟩

theorem Colours.range (h : Colours f g) (cap : Isolated w)
    (c : Clean f.ports f.black X) : X.image g = f.heads X := by
  ext j
  constructor
  · intro hj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (c.sub hx)
    rw [h i hi]
    exact mem_filter.mpr ⟨(root_spec hi).1, ((Fold.whole_clean cap c).root_iff hi).mpr hx⟩
  intro hj
  obtain ⟨a,b⟩ := mem_filter.mp hj
  exact mem_image.mpr ⟨_,b,(h j (mem_filter.mp a).1).trans (root_start a)⟩

theorem Colours.same (h : Colours f g) (cap : Isolated w) {x y z : Site}
    (hx : x ∈ f.black) (hy : y ∈ f.black) (a : z ∈ f.ports x) (b : z ∈ f.ports y) :
    g x = g y := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  rw [h i hi,h j hj]
  exact Fold.common_port cap hi hj a b

theorem Colours.fiber (h : Colours f g) (cap : Isolated w)
    (c : Clean f.ports f.black X) {j : Idx w} (hj : j ∈ f.heads X) :
    (block w j).image f.pos = X.filter (fun x => g x = j) := by
  ext x
  constructor
  · intro e
    obtain ⟨i,hi,rfl⟩ := mem_image.mp e
    obtain ⟨hh,hr⟩ := mem_filter.mp hi
    have a := (Fold.whole_clean cap c).root_iff hh
    rw [hr] at a
    exact mem_filter.mpr ⟨a.mp (mem_filter.mp hj).2,(h i hh).trans hr⟩
  intro e
  obtain ⟨hx,eq⟩ := mem_filter.mp e
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (c.sub hx)
  exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,(h i hi).symm.trans eq⟩,rfl⟩

theorem Ports.pair {P : Ports} (p : External P X) {x y z : Site}
    (hx : x ∈ X) (cover : ∀ q, Adj x q → q ∉ X → q = y ∨ q = z) :
    P x = {y,z} := by
  apply eq_of_subset_of_card_le
  · intro q hq
    obtain ⟨a,b⟩ := mem_sdiff.mp (p.outside _ hx hq)
    simpa only [mem_insert,mem_singleton] using cover q (mem_around.mp a) b
  rw [p.count x hx]
  simpa only [card_singleton] using card_insert_le y ({z} : Finset Site)

variable {p l r : ℤ} {e : Chart}

theorem Rows.pair {P : Ports} (row : Rows X e p l r) (ext : External P X)
    {x y z : Site} (hx : rowSites p l r x)
    (cover : ∀ q, Adj x q → ¬rowSites p l r q → q = y ∨ q = z) :
    P (e.map x) = {e.map y,e.map z} := by
  apply Ports.pair ext ((row.mem x).mpr hx)
  intro v
  obtain ⟨q,rfl⟩ := e.map.surjective v
  rw [e.adj,row.mem,e.map.injective.eq_iff,e.map.injective.eq_iff]
  exact cover q

theorem Rows.lower {P : Ports} (row : Rows X e p l r) (ext : External P X)
    {a : ℤ} (h : 1 ≤ a ∧ a ≤ p-2) :
    P (e.map (a,0)) = {e.map (a-1,-1),e.map (a,-1)} := by
  have := row.left
  have := row.right
  refine row.pair ext (by simp [rowSites]; omega) ?_
  intro z
  simp only [Adj,dirs,mem_insert,mem_singleton,Prod.ext_iff,Prod.fst_sub,Prod.snd_sub,rowSites]
  omega

theorem Rows.upper {P : Ports} (row : Rows X e p l r) (ext : External P X)
    {a : ℤ} (h : l+1 ≤ a ∧ a ≤ r-2) :
    P (e.map (a,1)) = {e.map (a,2),e.map (a+1,2)} := by
  have := row.left
  have := row.right
  refine row.pair ext (by simp [rowSites]; omega) ?_
  intro z
  simp only [Adj,dirs,mem_insert,mem_singleton,Prod.ext_iff,Prod.fst_sub,Prod.snd_sub,rowSites]
  omega

end TriAPX
