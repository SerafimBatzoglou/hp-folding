module

public import SquareFold.CloseRing
public import SquareFold.ArcSix

/-! Full-spacing matches may be nested any number of times. Three
blocks of matches use two changes of direction in the same table. -/
@[expose] public section
namespace SquareFold.Swing
open SquareHP
open Sites (Board)
variable {w : Word} {b : Board w} {H : ℕ} {i j : Bool}
  {T A B C D E F : Finset ℤ}

theorem Near.Low.full {L : List Matchup} (z : Low b H)
    (ok : ∀ m ∈ L, m.Valid b) (chain : L.Pairwise Inside) : L.length ≤ H := by
  refine z.bound ⟨L,?_,chain.imp ?_,rfl⟩
  · intro m p
    have h := ok m p
    exact ⟨h.l,h.r,⟨by have := h.gap.1; omega,h.gap.2⟩,h.room⟩
  intro x y p
  unfold Inside Gap at p
  unfold Approach
  split <;> omega

theorem two_rows (t : Tight b.n T)
    (a : Group b T i A) (f : Group b T (!i) F)
    (u : Group b T j B) (e : Group b T (!j) E)
    (ab : Before A B) (ef : Before E F) :
    ∀ x ∈ zipEnds i A F, ∀ y ∈ zipEnds j B E, Inside x y := by
  intro x p y q
  obtain ⟨_,l,r⟩ := mem p
  obtain ⟨_,v,g⟩ := mem q
  exact ⟨(t _ (a.1 l) _ (u.1 v) (ab _ l _ v)).1,
    (t _ (e.1 g) _ (f.1 r) (ef _ g _ r)).1⟩

theorem Near.Low.limited (z : Low b H) : Arcs.Limited b H := by
  intro i T A B C D h
  have c : Group b T (!(!i)) C := by simpa using h.c
  have chain : (zipEnds i A D ++ zipEnds (!i) B C).Pairwise Inside :=
    List.pairwise_append.mpr ⟨Swing.ordered h.tight h.a h.d,Swing.ordered h.tight h.u c,
      two_rows h.tight h.a h.d h.u c h.ab h.cd⟩
  have := z.full (fun _ m => (List.mem_append.mp m).elim
    (valid h.tight h.a h.d h.ad) (valid h.tight h.u c h.bc)) chain
  simpa only [List.length_append,size] using this

theorem Before.via (ab : Before A B) (bc : Before B C) (k : B.Nonempty) : Before A C := by
  obtain ⟨y,l⟩ := k
  exact fun _ i _ j => (ab _ i y l).trans (bc y l _ j)

structure Six (b : Board w) (i : Bool) (T A B C D E F : Finset ℤ) : Prop where
  tight : Tight b.n T
  a : Group b T i A
  u : Group b T (!i) B
  c : Group b T i C
  d : Group b T (!i) D
  e : Group b T i E
  f : Group b T (!i) F
  ab : Before A B
  bc : Before B C
  cd : Before C D
  de : Before D E
  ef : Before E F
  ha : A.Nonempty
  hb : B.Nonempty
  hc : C.Nonempty
  hd : D.Nonempty
  he : E.Nonempty
  hf : F.Nonempty

namespace Six
variable (h : Six b i T A B C D E F)
include h

theorem rotate :
    Six b (!i) (B ∪ C ∪ D ∪ E ∪ F ∪ shift b.n A) B C D E F (shift b.n A) := by
  have sub : B ∪ C ∪ D ∪ E ∪ F ⊆ T :=
    Finset.union_subset (Finset.union_subset (Finset.union_subset (Finset.union_subset
      h.u.1 h.c.1) h.d.1) h.e.1) h.f.1
  have ac := h.ab.via h.bc h.hb
  have ad := ac.via h.cd h.hc
  have ae := ad.via h.de h.hd
  have af := ae.via h.ef h.he
  have sep : Before A (B ∪ C ∪ D ∪ E ∪ F) := by
    intro x hx y hy
    simp only [Finset.mem_union] at hy
    rcases hy with (((p|p)|p)|p)|p
    · exact h.ab _ hx _ p
    · exact ac _ hx _ p
    · exact ad _ hx _ p
    · exact ae _ hx _ p
    exact af _ hx _ p
  refine ⟨h.tight.rotate b.even h.a.1 sub sep,
    ⟨by intro x hx; simp [hx],h.u.2⟩,⟨by intro x hx; simp [hx],?_⟩,
    ⟨by intro x hx; simp [hx],h.d.2⟩,⟨by intro x hx; simp [hx],?_⟩,
    ⟨by intro x hx; simp [hx],h.f.2⟩,⟨Finset.subset_union_right,?_⟩,
    h.bc,h.cd,h.de,h.ef,af.rotate h.tight h.a.1 h.f.1,h.hb,h.hc,h.hd,h.he,h.hf,?_⟩
  · simpa using h.c.2
  · simpa using h.e.2
  · intro x hx
    obtain ⟨y,j,rfl⟩ := Finset.mem_image.mp hx
    simpa using (h.a.2 _ j).plus
  exact h.ha.image _

theorem nested (z : Near.Low b H) :
    min A.card F.card + min B.card E.card + min C.card D.card ≤ H := by
  have e : Group b T (!(!i)) E := by simpa using h.e
  have ac := h.ab.via h.bc h.hb
  have df := h.de.via h.ef h.he
  have af := (ac.via h.cd h.hc).via df h.hd
  have be := (h.bc.via h.cd h.hc).via h.de h.hd
  have chain : (zipEnds i A F ++ zipEnds (!i) B E ++ zipEnds i C D).Pairwise Inside := by
    refine List.pairwise_append.mpr ⟨List.pairwise_append.mpr ⟨ordered h.tight h.a h.f,
      ordered h.tight h.u e,two_rows h.tight h.a h.f h.u e h.ab h.ef⟩,ordered h.tight h.c h.d,?_⟩
    intro x p
    exact (List.mem_append.mp p).elim (two_rows h.tight h.a h.f h.c h.d ac df x)
      (two_rows h.tight h.u e h.c h.d h.bc h.de x)
  have := z.full (fun _ m => (List.mem_append.mp m).elim (fun j => (List.mem_append.mp j).elim
    (valid h.tight h.a h.f af) (valid h.tight h.u e be)) (valid h.tight h.c h.d h.cd)) chain
  simpa only [List.length_append,size] using this

theorem first_two (z : Near.Low b H) :
    TestPair H A.card C.card B.card (D.card+F.card) := by
  have df := h.de.via h.ef h.he
  have cf := h.cd.via df h.hd
  have bd := h.bc.via h.cd h.hc
  have bf := bd.via df h.hd
  have ad := h.ab.via bd h.hb
  have af := ad.via df h.hd
  have r : Group b T (!i) (D ∪ F) :=
    ⟨Finset.union_subset h.d.1 h.f.1,fun x m => (Finset.mem_union.mp m).elim (h.d.2 x) (h.f.2 x)⟩
  have k : Four b i T A B C (D ∪ F) :=
    ⟨h.tight,h.a,h.u,h.c,r,h.ab,h.ab.via h.bc h.hb,
      fun x m y p => (Finset.mem_union.mp p).elim (ad x m y) (af x m y),
      h.bc,fun x m y p => (Finset.mem_union.mp p).elim (bd x m y) (bf x m y),
      fun x m y p => (Finset.mem_union.mp p).elim (h.cd x m y) (cf x m y)⟩
  simpa only [shift_card,Finset.card_union_of_disjoint df.disjoint] using
    (Arcs.Limited.six z.limited k.rotate).flip

end Six
end SquareFold.Swing
