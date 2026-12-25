module
public import TriAPX.Difference

/-! Glue the two contact cycles along their common forward interval.
The potentials differ near that interval whenever the page bits differ. -/
@[expose] public section
namespace TriAPX.Arc
open Finset

variable {w : Word} {f : Fold w} (C D : Arc f)

def boundary := (Icc C.lo D.lo ∪ Icc (min C.hi D.hi) (max C.hi D.hi)).image f.pos

def Overlaps := C.lo.val < D.lo.val ∧ D.lo.val < C.hi.val ∧ C.hi ≠ D.hi

def commonIndex (j : Idx w) := D.lo.val < j.val ∧ j.val < min C.hi.val D.hi.val

theorem together (ord : C.Overlaps D) {j : Idx w} (h : C.commonIndex D j) :
    j ∈ C.span ∧ j ∈ D.span ∧ C.after j = D.after j ∧ C.prior j = D.prior j := by
  unfold Overlaps at ord
  unfold commonIndex at h
  simp only [inside,Fin.le_def,after,prior,Fin.ext_iff]
  split_ifs <;> omega

theorem agree (ord : C.Overlaps D) (z : Site) (hz : z ∉ C.boundary D) (t : Site) :
    C.wind.val z t = D.wind.val z t := by
  by_cases visit : ∃ j, f.pos j = z
  · obtain ⟨j,rfl⟩ := visit
    by_cases h : C.commonIndex D j
    · obtain ⟨a,b,u,v⟩ := C.together D ord h
      rw [C.turn a,D.turn b,u,v]
    have no : j ∉ Icc C.lo D.lo ∪ Icc (min C.hi D.hi) (max C.hi D.hi) :=
      fun m => hz (mem_image_of_mem _ m)
    unfold Overlaps at ord
    unfold commonIndex at h
    simp only [mem_union,mem_Icc,min_le_iff,le_max_iff,Fin.le_def] at no
    have c : j ∉ C.span := by rw [C.inside,Fin.le_def,Fin.le_def]; omega
    have d : j ∉ D.span := by rw [D.inside,Fin.le_def,Fin.le_def]; omega
    rw [C.clear c,D.clear d]
  have off (B : Arc f) : B.wind.val z t = 0 :=
    B.off (fun j _ eq => visit ⟨j,eq⟩) t
  rw [off,off]

theorem trapped (ord : C.Overlaps D) (pg : C.page ≠ D.page)
    {j : Idx w} (h : C.commonIndex D j) : Enclosed (C.boundary D) (f.pos j) := by
  obtain ⟨a,b,u,_⟩ := C.together D ord h
  obtain ⟨k,m⟩ := (C.next a).ray
  apply Flow.enclose_difference (C.confined le_rfl) (D.confined le_rfl)
    (C.agree D ord) (i := k)
  intro eq
  have ce := C.left_eq m
  rw [u] at m
  have de := D.left_eq m
  rw [C.left_constant a] at ce
  rw [D.left_constant b] at de
  apply pg
  rw [page,page,ce,de,eq]

end TriAPX.Arc

namespace TriAPX.Fold
open Finset
variable {w : Word} (f : Fold w) {s : ℕ} {a b c d : Edge w}

theorem opposite_encloses (ha : a ∈ f.contacts) (hb : b ∈ f.contacts)
    (lo : a.1.val < b.1.val) (inA : b.1.val < a.2.val) (ne : a.2 ≠ b.2)
    (pg : f.page a ≠ f.page b) {j : Idx w}
    (left : b.1.val < j.val) (right : j.val < min a.2.val b.2.val) :
    Enclosed ((Icc a.1 b.1 ∪ Icc (min a.2 b.2) (max a.2 b.2)).image f.pos) (f.pos j) := by
  rw [page,dite_eq_left ha,page,dite_eq_left hb] at pg
  exact (f.loop a ha).trapped (f.loop b hb) ⟨lo,inA,ne⟩ pg ⟨left,right⟩

/-- The interleaving pair in Section 5. -/
theorem interleaved (tail : Tailed w s) (ha : a ∈ f.contacts) (hb : b ∈ f.contacts)
    (alt : Alternates Fin.val a b) {j : Idx w}
    (left : b.1.val < j.val) (right : j.val < a.2.val) :
    Enclosed ((Icc a.1 b.1 ∪ Icc a.2 b.2).image f.pos) (f.pos j) := by
  have u : a.2 < b.2 := alt.2.2
  have q := f.opposite_encloses ha hb alt.1 alt.2.1 u.ne (f.two_pages tail ha hb alt)
    left (lt_min right (right.trans alt.2.2))
  rwa [min_eq_left u.le,max_eq_right u.le] at q

/-- In Section 4, A encloses B in the word. The three interleavings
A with C, C with D and D with B force opposite page bits. -/
theorem three_links (tail : Tailed w s) (ha : a ∈ f.contacts) (hb : b ∈ f.contacts)
    (hc : c ∈ f.contacts) (hd : d ∈ f.contacts)
    (ca : Alternates Fin.val c a) (cd : Alternates Fin.val c d) (db : Alternates Fin.val d b) :
    f.page a ≠ f.page b := by
  have p := f.two_pages tail hc ha ca
  have q := f.two_pages tail hc hd cd
  have r := f.two_pages tail hd hb db
  cases x : f.page c <;> cases y : f.page d <;> simp_all

theorem nested (tail : Tailed w s) (ha : a ∈ f.contacts) (hb : b ∈ f.contacts)
    (hc : c ∈ f.contacts) (hd : d ∈ f.contacts)
    (ca : Alternates Fin.val c a) (cd : Alternates Fin.val c d) (db : Alternates Fin.val d b)
    (start : a.1.val < b.1.val) (ends : b.2.val < a.2.val) {j : Idx w}
    (left : b.1.val < j.val) (right : j.val < b.2.val) :
    Enclosed ((Icc a.1 b.1 ∪ Icc b.2 a.2).image f.pos) (f.pos j) := by
  have pg := f.three_links tail ha hb hc hd ca cd db
  have u : b.2 < a.2 := ends
  have q := f.opposite_encloses ha hb start (by omega) u.ne' pg
    left (lt_min (right.trans ends) right)
  rwa [min_eq_right u.le,max_eq_left u.le] at q

end TriAPX.Fold
