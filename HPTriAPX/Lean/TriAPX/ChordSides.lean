module
public import TriAPX.ChordJump

/-! Enclosure on the two sides of the chord. Earlier in the reading
of the insert means a larger index in the actual HP word. -/
@[expose] public section
namespace TriAPX.Chord
open Finset
variable {w : Word} {f : Fold w} {P : ContactPair f} (C : Chord P)
  (K : Skips f C.lo C.hi) {s : ℕ} (tail : Tailed w s) {j : Idx w}
include tail

theorem enclosed {z : Site} {q : Ray} {top : Bool} (nz : C.field K top z q ≠ 0) :
    Enclosed (C.border K top) z :=
  enclose_field (fun _ h => C.finite K top tail h) (C.travel K top)
    (C.flat K top tail) nz

theorem earlier (u : C.hi < j) (v : j < P.a.2) :
    Enclosed (C.border K true) (f.pos j) := by
  have m := max_lt_iff.mp u
  have pg := f.two_pages tail P.ha C.hy
    ⟨lt_trans P.start C.second.1,C.second.2,C.rear.1⟩
  obtain ⟨q,ne⟩ := f.distinct_values P.ha C.hy pg
    (lt_trans (lt_trans C.front.1 C.front.2) (lt_trans C.first.1 m.1)) v
    m.2 (lt_trans v C.rear.1)
  apply C.enclosed K tail (q := q)
  rw [field,f.external_zero tail (a := C.x) (j := j) (Or.inr m.1),K.far tail (Or.inr u)]
  simpa [frame,adjust] using sub_ne_zero.mpr ne

theorem later (u : P.b.1 < j) (v : j < C.lo) :
    Enclosed (C.border K false) (f.pos j) := by
  have m := lt_min_iff.mp v
  have pg := f.two_pages tail C.hx P.hb
    ⟨C.front.2,C.first.1,lt_trans C.first.2 C.crossing⟩
  obtain ⟨q,ne⟩ := f.distinct_values P.hb C.hx pg.symm
    u (lt_trans m.1 (lt_trans C.first.2 C.crossing)) (lt_trans C.front.2 u) m.1
  apply C.enclosed K tail (q := q)
  rw [field,f.external_zero tail (a := C.y) (j := j) (Or.inl m.2),K.far tail (Or.inl v)]
  simpa [frame,adjust] using sub_ne_zero.mpr ne

theorem earlier_disk {D : Circuit} (rim : D.rim ⊆ (Ioo C.hi P.a.2).image f.pos)
    {z : Site} (h : z ∈ D.disk) : Enclosed (C.border K true) z := by
  apply (D.mem_disk.mp h).trans
  intro y hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (rim hy)
  exact C.earlier K tail (mem_Ioo.mp hi).1 (mem_Ioo.mp hi).2

theorem earlier_unit (B : ContactPair f) (u : C.hi < B.a.1) (v : B.last < P.a.2)
    {z : Site} (h : z ∈ B.circuit.disk) : Enclosed (C.border K true) z := by
  apply C.earlier_disk K tail _ h
  apply B.interval.trans
  apply image_mono
  intro i hi
  obtain ⟨l,r⟩ := mem_Icc.mp hi
  exact mem_Ioo.mpr ⟨lt_of_lt_of_le u l,lt_of_le_of_lt r v⟩

end TriAPX.Chord

namespace TriAPX.ContactPair
open Finset
variable {w : Word} {f : Fold w} (P B : ContactPair f) {s : ℕ}

/-- The outer frame need only have opposite page bits. Neither
orientation of the unit's second arc needs to be specified. -/
theorem contains_unit (tail : Tailed w s) (pg : f.page P.a ≠ f.page P.b)
    (u : P.b.1 < B.a.1) (v : B.last < min P.a.2 P.b.2) :
    B.circuit.disk ⊆ P.circuit.openSites := by
  intro z h
  apply mem_sdiff.mpr
  constructor
  · apply P.circuit.mem_disk.mpr
    apply (B.circuit.mem_disk.mp h).trans
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (B.interval hy)
    obtain ⟨l,r⟩ := mem_Icc.mp hi
    have mid : i ∈ P.middle := mem_Ioo.mpr ⟨lt_of_lt_of_le u l,lt_of_le_of_lt r v⟩
    exact P.circuit.mem_disk.mp
      (mem_sdiff.mp (P.open_part pg (mem_image_of_mem _ mid))).1
  intro hz
  rw [P.rim_eq] at hz
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  apply f.outer_access tail B.core.1 B.core.2 B.interval _ h
  rcases mem_union.mp hi with l|r
  · exact .inl (lt_of_le_of_lt (mem_Icc.mp l).2 u)
  exact .inr (lt_of_lt_of_le v (mem_Icc.mp r).1)

end TriAPX.ContactPair
