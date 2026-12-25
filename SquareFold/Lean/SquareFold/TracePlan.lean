module

public import SquareFold.TraceRows

/-! Apply the trace theorem independently to each side of a
physical alignment. Every column is retained at this stage. -/
@[expose] public section
namespace SquareFold.Alignment
open SquareHP SquareFold.Units

structure OrderedTrace (L Z : List Token) : Prop where
  order : oneTurn site Z
  space : L.IsChain (room Z)

theorem OrderedTrace.restrict {L U V : List Token} (p : OrderedTrace L U) (e : V.Sublist U) :
    OrderedTrace L V := by
  obtain ⟨M,r,a⟩ := p.order
  obtain ⟨Q,g,b⟩ := sub_rotation r.symm e
  exact ⟨⟨Q,g,a.sublist b⟩,p.space.imp fun _ _ h x y l t i j =>
    h x y l t (e.subset i) (e.subset j)⟩

theorem trace_aligned {C T : Finset ℤ} {L : List Token} {A B : List Column}
    (u : Bool) (h : 0 < net (ordered C T))
    (a : List.IsRotated (row (ordered C T)) A) (b : List.IsRotated (row L) B)
    (e : A.length = B.length) :
    OrderedTrace (ordered C T) (path u A B) := by
  obtain ⟨i,t⟩ := a.symm
  have q := window_row (b.trans (List.IsRotated.forall B i).symm)
  have s : (row (ordered C T)).length = (B.rotate i).length := by
    rw [← t,List.length_rotate,List.length_rotate,e]
  obtain ⟨⟨M,r,p⟩,k⟩ := trace_rows u h q s
  have z : List.IsRotated (path u A B) (path u (row (ordered C T)) (B.rotate i)) :=
    ⟨i,by rw [path,List.zipWith_rotate_distrib _ _ _ _ e,t]; rfl⟩
  exact ⟨⟨M,z.trans r,p⟩,k.imp fun _ _ f x y l t m n =>
    f x y l t (z.mem_iff.mp m) (z.mem_iff.mp n)⟩

abbrev Aligned := Cell ℤ ℤ × Cell ℤ ℤ

def marker (rev u : Bool) (p : Aligned) :=
  if rev then route (!u) p.2.slot p.1.slot else route u p.1.slot p.2.slot

variable {w : Word} {A B : Finset (Idx w)} (d : Disjoint A B) (h : units B < units A)

def columnsAt (k : ℕ) := (reading d h false).alignedCells (reading d h true) k

theorem column_trace (k : ℕ) (u rev : Bool) :
    OrderedTrace (inventory A B rev) ((columnsAt d h k).map (marker rev u)) := by
  let l := reading d h false
  let r := reading d h true
  have a : List.IsRotated (row (inventory A B false)) (l.cells.map Cell.slot) := by
    rw [Reading.slots]; exact .refl _
  have b : List.IsRotated (row (inventory A B true)) ((r.cells.rotate k).map Cell.slot) := by
    rw [List.map_rotate,Reading.slots]; exact (List.IsRotated.forall _ _).symm
  have e : (l.cells.map Cell.slot).length = ((r.cells.rotate k).map Cell.slot).length := by
    simp only [List.length_map,List.length_rotate,Reading.cell_count,l,r,
      (parameters d h false).1,(parameters d h true).1]
  change OrderedTrace _ ((l.cells.zip (r.cells.rotate k)).map _)
  rw [List.map_zip_eq_zipWith]
  cases rev with
  | false =>
    have z := trace_aligned u l.positive a b e
    rw [path,List.zipWith_map] at z
    exact z
  | true =>
    have z := trace_aligned (!u) r.positive b a e.symm
    rw [path,List.zipWith_map,List.zipWith_comm] at z
    exact z

end SquareFold.Alignment
