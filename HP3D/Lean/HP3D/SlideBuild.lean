module

public import HP3D.SlideSeal

/-! From independent shifted rows to a single honest bridge.
Foreign interior sites, for instance a vacant middle station in
another row, are permitted if disjointness is proved. -/
@[expose] public section
namespace HP3D.Lower.Slide
open Grid FccHP Finset

variable (s : Slide)

def part (u : Space) (B : ℕ → Finset Site) (k : ℕ) : Part :=
  ⟨s.start k,s.stop k,s.origin k,s.dest k,s.entry k,u k,s.exit k,B k⟩

structure Build (a : Gaps) (u : Space) (B : ℕ → Finset Site) : Prop where
  length : a.length = s.len
  placed : ∀ k ≤ s.last, Placed (s.contents a k) (u k)
    ((s.row k).pointAt 0) ((s.row k).pointAt (s.size k)) (7*s.size k) (B k)
  room : ∀ k ≤ s.last, u k ⊆ s.room k
  apart : ∀ k l, k < l → l ≤ s.last → ∀ p ∈ u k, p ∉ u l

variable {s} {a : Gaps} {u : Space} {B : ℕ → Finset Site}

namespace Build
variable (h : s.Build a u B)
include h

theorem valid {k : ℕ} (hk : k ≤ s.last) : (s.part u B k).Valid a := by
  obtain ⟨e,f⟩ := s.lim hk
  refine ⟨e.le,h.length.symm ▸ f,?_,?_,?_⟩
  · intro p i j
    exact (s.meet hk (h.room _ hk j) (.inl i)).1 i
  · rintro p (i|i) j
    · exact (s.end_apart k i j).elim
    exact (s.meet hk (h.room _ hk i) (.inr j)).2 j
  have g := h.placed _ hk
  rw [s.init_row,s.end_row hk] at g
  exact g

theorem cover {k : ℕ} (hk : k ≤ s.last) {p : Cell} (e : p ∈ (s.part u B k).all) :
    p ∈ s.ribbon k ∪ s.room k := by
  rcases e with (i|i)|i
  · exact .inl (.inl i)
  · exact .inr (h.room k hk i)
  exact .inl (.inr i)

theorem lineup : Lineup a (s.part u B) s.last := by
  refine ⟨s.first,s.final.trans h.length.symm,fun _ hk => h.valid hk,
    fun _ hk => ⟨s.jump hk,s.lanes hk⟩,?_,fun _ hk _ v => s.height_ok hk (h.cover hk v)⟩
  intro k l e f p i j
  have b := e.le.trans f
  have x : p ∉ s.ribbon k := fun d => s.separate e.ne d (h.cover f j)
  have y : p ∉ s.ribbon l := fun d => s.separate e.ne.symm d (h.cover b i)
  exact h.apart k l e f p
    ((i.resolve_right (fun w => x (.inr w))).resolve_left (fun w => x (.inl w)))
    ((j.resolve_right (fun w => y (.inr w))).resolve_left (fun w => y (.inl w)))

theorem earns :
    ∃ C, (∀ k ≤ s.last, B k ⊆ C) ∧ credit a C ≤ 10*gain 6 a + 176280 :=
  h.lineup.earns

theorem volume_le (S : Finset Site) (g : ∀ p ∈ S, ∃ k ≤ s.last, p ∈ B k) :
    volume S + 2*positives a ≤ 2*value 6 a + 2*a.length := by
  obtain ⟨C,b,f⟩ := h.earns
  have e : S ⊆ C := by
    intro p hp
    obtain ⟨k,hk,hp⟩ := g _ hp
    exact b k hk hp
  have := volume_mono e
  unfold credit gain price at f
  omega

end Build

def plane (s : Slide) := wall (s.w-1) 0 (s.N-1)

theorem plane_min (s : Slide) :
    9*s.len ≤ volume s.plane + 36*(s.w+s.N) := by
  have e := wall_min (s.w-1) (s.N-1)
  rw [Nat.sub_add_cancel (by have := s.wide; omega),Nat.sub_add_cancel s.pos] at e
  exact e

theorem plane_rows {p : Site} (h : p ∈ s.plane) :
    ∃ k ≤ s.last, p ∈ bar 0 (color k) (level k) (s.w-1) := by
  obtain ⟨q,rfl,t⟩ := wall_site h
  obtain ⟨i,j,_,l,r⟩ := wall_mem.mp h
  obtain ⟨k,e,b,c⟩ := s.exists_row l (by have := s.pos; omega) t
  exact ⟨k,e,bar_mem.mpr ⟨i,j,c.symm,b.symm⟩⟩

theorem Build.score (h : s.Build a u B) (cost : ℕ → ℕ)
    (g : ∀ k ≤ s.last, Near (bar 0 (color k) (level k) (s.w-1)) (B k) (cost k)) :
    7*a.length + 2*positives a ≤
      2*value 6 a + 18*(∑ k ∈ range (2*s.N), cost k) + 36*(s.w+s.N) := by
  obtain ⟨C,b,f⟩ := h.earns
  have q : Near s.plane C (∑ k ∈ range (2*s.N), cost k) := by
    choose! D le sub using g
    refine ⟨(range (2*s.N)).biUnion D,(card_biUnion_le).trans ?_,?_⟩
    · exact sum_le_sum fun k hk => le k (by rw [mem_range] at hk; unfold last; omega)
    intro p hp
    obtain ⟨k,e,j⟩ := plane_rows hp
    rcases mem_union.mp (sub k e j) with v|v
    · exact mem_union_left _ (b k e v)
    exact mem_union_right _ (mem_biUnion.mpr ⟨k,mem_range.mpr
      (by unfold last at e; have := s.pos; omega),v⟩)
  have r := remove q (fun _ t => max_degree t)
  have v := s.plane_min
  rw [← h.length] at v
  unfold credit gain price at f
  omega

end HP3D.Lower.Slide
