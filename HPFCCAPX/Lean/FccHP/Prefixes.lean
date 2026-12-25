module

public import FccHP.FlatRegion

/-! Rightward alternating prefixes on the actual word. Every unmarked
H with an inadequate prefix is recorded explicitly as a seed. -/
@[expose] public section
namespace FccHP

variable {w : Word} {i j k : Idx w} {L : ℕ}

def Center (i : Idx w) := i ∈ hs w ∧ alt i = ∅

structure Prefix (L : ℕ) (i : Idx w) : Prop where
  center : Center i
  room : i.val + L < w.length
  step : ∀ j k : Idx w, i.val < j.val → j.val+1 = k.val → k.val ≤ i.val+L → k ∈ alt j

open scoped Classical in
noncomputable def prefixSeeds (w : Word) (L : ℕ) :=
  (hs w).filter fun i => Center i ∧ ¬ Prefix L i

def segment (L : ℕ) (i : Idx w) :=
  Finset.univ.filter fun j : Idx w => i.val < j.val ∧ j.val ≤ i.val+L

theorem segment_mem : j ∈ segment L i ↔ i.val < j.val ∧ j.val ≤ i.val+L := by simp [segment]

theorem Prefix.card (h : Prefix L i) : (segment L i).card = L := by
  conv_rhs => rw [← Finset.card_range L]
  apply Finset.card_bij (fun j _ => j.val - (i.val+1))
  · intro j l
    have m := segment_mem.mp l
    rw [Finset.mem_range]
    omega
  · intro j a k b e
    have u := segment_mem.mp a
    have v := segment_mem.mp b
    apply Fin.ext
    omega
  · intro n l
    have k := h.room
    rw [Finset.mem_range] at l
    refine ⟨⟨i.val+1+n,by omega⟩,segment_mem.mpr ?_,?_⟩ <;> dsimp <;> omega

theorem Prefix.before (a : Prefix L i) (b : Center j)
    (m : k ∈ segment L i) (n : k ∈ segment L j) : j.val ≤ i.val := by
  by_contra! e
  have l := segment_mem.mp m
  have r := segment_mem.mp n
  let t : Idx w := ⟨j.val+1,by omega⟩
  have g := a.step j t e rfl (by dsimp [t]; omega)
  rw [b.2] at g
  exact Finset.notMem_empty _ g

theorem segment_count (I : Finset (Idx w)) (a : ∀ i ∈ I, Prefix L i) :
    (I.biUnion (segment L)).card = I.card * L := by
  have disj : (I : Set (Idx w)).PairwiseDisjoint (segment L) := by
    apply Finset.pairwiseDisjoint_iff.mpr
    rintro i hi j hj ⟨k,t⟩
    obtain ⟨l,r⟩ := Finset.mem_inter.mp t
    have u := a _ hi
    have v := a _ hj
    exact Fin.ext (Nat.le_antisymm (v.before u.center r l) (u.before v.center l r))
  rw [Finset.card_biUnion disj]
  exact (Finset.sum_congr rfl (fun i h => (a i h).card)).trans
    (by rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id])

theorem Prefix.head (a : Prefix L i) (l : 2 ≤ L) :
    ∃ j : Idx w, i.val+1 = j.val ∧ j ∈ hs w ∧ (alt j).Nonempty := by
  have room := a.room
  let u : Idx w := ⟨i.val+1,by omega⟩
  let v : Idx w := ⟨i.val+2,by omega⟩
  refine ⟨u,rfl,?_,v,a.step u v (by dsimp [u]; omega) rfl (by dsimp [v]; omega)⟩
  have e : w.get i = w.get u := by
    by_contra n
    have h : u ∈ alt i := mem_alt.mpr ⟨.inl rfl,n⟩
    rw [a.center.2] at h
    exact Finset.notMem_empty _ h
  exact mem_hs.mpr (e.symm.trans (mem_hs.mp a.center.1))

namespace Fold
variable {f : Fold w} {x : Site}

theorem interior_of_center (a : Center i) (c : f.Good (f.pos i)) : f.Interior (f.pos i) := by
  refine ⟨(f.black_pos).mpr a.1,Finset.eq_empty_of_forall_notMem ?_⟩
  intro y o
  obtain ⟨v,m,_⟩ := c.covers o
  rw [f.marks_pos,a.2,Finset.image_empty] at m
  exact Finset.notMem_empty _ m

theorem Interior.center (a : f.Interior (f.pos i)) : Center i := by
  have sub := f.marks_subset (f.pos i)
  rw [f.marks_pos,a.2] at sub
  exact ⟨f.black_pos.mp a.1,Finset.image_eq_empty.mp (Finset.subset_empty.mp sub)⟩

open scoped Classical in
theorem Interior.prefix (a : f.Interior x) (e : x ∉ (prefixSeeds w L).image f.pos) :
    ∃ i : Idx w, f.pos i = x ∧ Prefix L i := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp a.1
  have c := a.center
  exact ⟨i,rfl,by
    by_contra n
    exact e (Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨c.1,c,n⟩,rfl⟩)⟩

theorem alt_opp (f : Fold w) (h : k ∈ alt j) : f.pos k ∈ f.opps (f.pos j) :=
  f.marks_subset _ (f.mem_marks.mpr ⟨j,rfl,k,h,rfl⟩)

theorem prefix_head (f : Fold w) (a : Prefix L i) (l : 2 ≤ L) :
    ∃ j : Idx w, i.val+1 = j.val ∧ f.pos j ∈ f.black ∧ (f.opps (f.pos j)).Nonempty := by
  obtain ⟨u,k,g,v,h⟩ := a.head l
  exact ⟨u,k,f.black_pos.mpr g,f.pos v,f.alt_opp h⟩

theorem prefix_path (f : Fold w) (a : Prefix L i) (e : i.val+1 = j.val)
    (h : k ∈ segment L i) :
    f.Reach (box L (f.pos i)) (f.pos j) (f.pos k) := by
  have path (n : ℕ) (u : Idx w) (g : u.val = i.val+1+n) (l : n+1 ≤ L) :
      f.pos u ∈ box (n+1) (f.pos i) ∧
      f.Reach (box L (f.pos i)) (f.pos j) (f.pos u) := by
    induction n generalizing u with
    | zero =>
      have eq : u = j := Fin.ext (by omega)
      subst u
      have near := adj_box (f.step i j e)
      exact ⟨near,.start (box_mono near (by omega))⟩
    | succ n ih =>
      let t : Idx w := ⟨i.val+1+n,by omega⟩
      obtain ⟨m,r⟩ := ih t rfl (by omega)
      have step : t.val+1 = u.val := by dsimp [t]; omega
      have near := box_add m (adj_box (f.step t u step))
      exact ⟨near,r.step (box_mono near l)
        (f.alt_opp (a.step t u (by dsimp [t]; omega) step (by omega)))⟩
  have m := segment_mem.mp h
  exact (path (k.val-(i.val+1)) k (by omega) (by omega)).2

end Fold
end FccHP
