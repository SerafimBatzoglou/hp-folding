module
public import TriAPX.Lengths

/-! Every retained component containing a marker has exactly two.
They have the same label and an actual HH adjacency. -/
@[expose] public section
namespace TriAPX
open Finset

def OddBlocks (w : Word) : Prop :=
  ∀ j ∈ starts w, ∃ n : ℕ, (block w j).card = 2*n+1

def markers (w : Word) : Finset (Idx w) :=
  (starts w).filter fun i => 1 < (block w i).card

variable {w : Word} {X : Finset Site} {f : Fold w} {g : Site → Idx w}

theorem Fold.large_marker (cap : Isolated w) (c : Clean f.ports f.black X)
    {m : Idx w} (hm : m ∈ markers w) (mx : m ∈ f.heads X) : 6 < X.card := by
  have sub : f.heads X ⊆ f.members X := by
    intro i hi
    obtain ⟨s,t⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨(mem_filter.mp s).1,t⟩
  by_contra bad
  have eq : f.heads X = f.members X := eq_of_subset_of_card_le sub (by
    rw [Fold.six_heads cap c,count_members c.sub]
    omega)
  have u : block w m ⊆ {m} := by
    intro i hi
    obtain ⟨hh,hr⟩ := mem_filter.mp hi
    have h := (Fold.whole_clean cap c).root_iff hh
    rw [hr] at h
    have e : i ∈ f.members X := mem_filter.mpr ⟨hh,h.mp (mem_filter.mp mx).2⟩
    rw [←eq] at e
    exact mem_singleton.mpr ((root_start (mem_filter.mp e).1).symm.trans hr)
  have h := card_le_card u
  rw [card_singleton] at h
  exact (not_lt.mpr h) (mem_filter.mp hm).2

theorem Colours.recover (h : Colours f g) (c : Clean f.ports f.black X) {x : Site}
    (hx : x ∈ X) : ∃ i ∈ hs w, f.pos i = x ∧ root w i = g x := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (c.sub hx)
  exact ⟨_,hi,rfl,(h i hi).symm⟩

/-- The endpoints below are letter indices. The heads in the intersection
are the two block starts. -/
theorem Fold.paired (cap : Isolated w) (odd : OddBlocks w)
    (c : Clean f.ports f.black X) {m : Idx w}
    (hm : m ∈ markers w) (mx : m ∈ f.heads X) :
    ∃ i ∈ hs w, ∃ j ∈ hs w, Adj (f.pos i) (f.pos j) ∧
      root w i ≠ root w j ∧ (block w (root w i)).card = (block w (root w j)).card ∧
      markers w ∩ f.heads X = {root w i,root w j} := by
  obtain ⟨e,p,l,r,row⟩ := (c.sharp (f.external cap)).rows (f.diamond cap c)
    (large_marker cap c hm mx)
  obtain ⟨g,h⟩ := f.colouring c
  have := row.left
  have := row.right
  have := row.size
  let a := g (e.map (1,0))
  let b := g (e.map (l+1,1))
  have ha : e.map (1,0) ∈ X := (row.mem _).mpr (by simp [rowSites]; omega)
  have hb : e.map (l+1,1) ∈ X := (row.mem _).mpr (by simp [rowSites]; omega)
  have ra : (1,0) ∈ reps p l r := by simp [reps]
  have rb : (l+1,1) ∈ reps p l r := by simp [reps]
  have ga : a ∈ f.heads X := (h.range cap c) ▸ mem_image_of_mem g ha
  have gb : b ∈ f.heads X := (h.range cap c) ▸ mem_image_of_mem g hb
  have ne : a ≠ b := by
    intro eq
    have bad := h.separate cap c row ra rb eq
    simp at bad
  have ca : (block w a).card = (p-2+1-1).toNat := by
    apply h.lengths cap c row ra ha 1 (p-2) 0
    intro y
    rw [row.low]
    unfold rowSites
    omega
  have cb : (block w b).card = (r-2+1-(l+1)).toNat := by
    apply h.lengths cap c row rb hb (l+1) (r-2) 1
    intro y
    rw [row.high]
    unfold rowSites
    omega
  obtain ⟨k,hk⟩ := odd a (mem_filter.mp ga).1
  obtain ⟨q,hq⟩ := odd b (mem_filter.mp gb).1
  have eq : (block w a).card = (block w b).card := by omega
  have restrict (x) (hx : x ∈ markers w) (tx : x ∈ f.heads X) : x = a ∨ x = b := by
    by_cases s : x = a
    · exact .inl s
    refine .inr (not_ne_iff.mp fun t => ?_)
    exact (not_lt.mpr (h.other cap c row tx s t)) (mem_filter.mp hx).2
  have ma : 1 < (block w a).card := by
    have sz := (mem_filter.mp hm).2
    rcases restrict _ hm mx with rfl|rfl <;> omega
  have mb : 1 < (block w b).card := eq ▸ ma
  obtain ⟨i,hi,ei,ri⟩ := h.recover c ha
  obtain ⟨j,hj,ej,rj⟩ := h.recover c hb
  refine ⟨i,hi,j,hj,?_,?_,?_,?_⟩
  · rw [ei,ej,e.adj]
    simp only [Adj,dirs,mem_insert,mem_singleton,Prod.ext_iff,Prod.fst_sub,Prod.snd_sub]
    omega
  · rw [ri,rj]
    exact ne
  · rw [ri,rj]
    exact eq
  rw [ri,rj]
  ext x
  rw [mem_inter,mem_insert,mem_singleton]
  constructor
  · exact fun t => restrict x t.1 t.2
  rintro (rfl|rfl)
  · exact ⟨mem_filter.mpr ⟨(mem_filter.mp ga).1,ma⟩,ga⟩
  exact ⟨mem_filter.mpr ⟨(mem_filter.mp gb).1,mb⟩,gb⟩

end TriAPX
