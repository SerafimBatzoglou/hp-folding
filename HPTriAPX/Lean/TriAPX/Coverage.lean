module
public import TriAPX.Scan

/-! The scan loses at most 22(U-S) markers. It does not compute
components or assume a decomposition as part of the input. -/
@[expose] public section
namespace TriAPX.Fold
open Finset
variable {w : Word} {X : Finset Site} {f : Fold w} {i j : Idx w}

theorem orient (cap : Isolated w) (hi : i ∈ hs w) (hj : j ∈ hs w)
    (h : Adj (f.pos i) (f.pos j)) (ne : root w i ≠ root w j)
    (eq : (block w (root w i)).card = (block w (root w j)).card)
    (sub : roots (i,j) ⊆ markers w) :
    ∃ a ∈ f.candidates, roots a = roots (i,j) := by
  have e : i.val ≠ j.val := fun p => h.ne (congrArg f.pos (Fin.ext p))
  by_cases u : i.val < j.val
  · have := cap.sep _ hi _ hj
    exact ⟨(i,j),mem_filter.mpr ⟨(f.mem_contacts).mpr
      ⟨mem_hs.mp hi,mem_hs.mp hj,h,by omega⟩,ne,sub,eq⟩,rfl⟩
  have := cap.sep _ hj _ hi
  have swap : roots (j,i) = roots (i,j) := by simp only [roots,pair_comm]
  refine ⟨(j,i),mem_filter.mpr ⟨(f.mem_contacts).mpr
    ⟨mem_hs.mp hj,mem_hs.mp hi,h.symm,by omega⟩,Ne.symm ne,?_,eq.symm⟩,swap⟩
  rw [swap]
  exact sub

theorem contact_whole (cap : Isolated w) (c : Clean f.ports f.black X)
    (hi : i ∈ hs w) (hj : j ∈ hs w) (adj : Adj (f.pos i) (f.pos j))
    (hx : root w i ∈ f.heads X) : root w j ∈ f.heads X := by
  have t := whole_clean cap c
  have ha := (t.root_iff hi).mp (mem_filter.mp hx).2
  exact mem_filter.mpr ⟨(root_spec hj).1,(t.root_iff hj).mpr
    (c.closed _ (f.pos_black.mpr hj) _ ha adj.symm)⟩

theorem local_candidates (cap : Isolated w) (c : Clean f.ports f.black X)
    {a : Edge w} (ha : a ∈ f.candidates)
    (meet : ¬ Disjoint (markers w ∩ f.heads X) (roots a)) :
    roots a ⊆ markers w ∩ f.heads X := by
  obtain ⟨k,hk,ka⟩ := not_disjoint_iff.mp meet
  have hx := (mem_inter.mp hk).2
  obtain ⟨ct,_,sub,_⟩ := mem_filter.mp ha
  obtain ⟨u,v,h,_⟩ := (f.mem_contacts (i := a.1) (j := a.2)).mp ct
  have hi := mem_hs.mpr u
  have hj := mem_hs.mpr v
  apply subset_inter sub
  simp only [roots,mem_insert,mem_singleton] at ka
  rcases ka with rfl|rfl
  · exact insert_subset hx (singleton_subset_iff.mpr (contact_whole cap c hi hj h hx))
  exact insert_subset (contact_whole cap c hj hi h.symm hx) (singleton_subset_iff.mpr hx)

theorem scan_covers (cap : Isolated w) (odd : OddBlocks w)
    (c : Clean f.ports f.black X) {m : Idx w} (hm : m ∈ markers w) (mx : m ∈ f.heads X) :
    m ∈ f.scan.biUnion roots := by
  obtain ⟨i,hi,j,hj,h,ne,eq,keys⟩ := paired cap odd c hm mx
  let T := markers w ∩ f.heads X
  have pair : T = roots (i,j) := keys
  obtain ⟨a,ha,eq'⟩ := orient cap hi hj h ne eq (by rw [← pair]; exact inter_subset_left)
  let S := f.candidates.filter fun b => roots b = T
  have hS : S.Nonempty := ⟨a,mem_filter.mpr ⟨ha,eq'.trans pair.symm⟩⟩
  obtain ⟨b,hb,low⟩ := exists_min_image S rankEdge hS
  obtain ⟨cand,bT⟩ := mem_filter.mp hb
  refine mem_biUnion.mpr ⟨b,mem_filter.mpr ⟨cand,?_⟩,bT.symm ▸ mem_inter.mpr ⟨hm,mx⟩⟩
  intro d hd meet
  rw [bT] at meet
  have sub := local_candidates cap c hd meet
  have dn := (mem_filter.mp hd).2.1
  apply low
  refine mem_filter.mpr ⟨hd,eq_of_subset_of_card_le sub ?_⟩
  rw [pair]
  simp [roots,dn,ne]

/-- Section 2, marker extraction for every injective fold of the input.
Both the marker pairs and their concrete contact endpoints are matchings. -/
theorem extract (f : Fold w) (cap : Isolated w) (odd : OddBlocks w) :
    (∀ a ∈ f.scan, a ∈ f.contacts ∧ (root w a.1).val < (root w a.2).val ∧
      roots a ⊆ markers w ∧ (block w (root w a.1)).card = (block w (root w a.2)).card) ∧
    (↑f.scan : Set (Edge w)).PairwiseDisjoint ends ∧
    (↑f.scan : Set (Edge w)).PairwiseDisjoint roots ∧
    (markers w \ f.scan.biUnion roots).card ≤ 11 * deficit f := by
  refine ⟨?_,f.scan_matching,f.scan_unique,?_⟩
  · intro a ha
    obtain ⟨u,_,v⟩ := f.scanned ha
    exact ⟨u,f.scan_order cap ha,v⟩
  obtain ⟨F,sel,_,bd⟩ := f.retain cap
  refine le_trans (card_le_card ?_) bd
  intro m h
  obtain ⟨hm,miss⟩ := mem_sdiff.mp h
  refine mem_sdiff.mpr ⟨(mem_filter.mp hm).1,?_⟩
  intro t
  obtain ⟨C,hC,mx⟩ := mem_biUnion.mp t
  exact miss (scan_covers cap odd (sel C hC).1 hm mx)

end TriAPX.Fold
