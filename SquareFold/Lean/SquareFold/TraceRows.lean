module

public import SquareFold.TraceRoute

/-! Concatenate the projected runs and return to the original
physical seam. Every seam between pieces starts with a center. -/
@[expose] public section
namespace SquareFold.Alignment

variable {ps : List (Piece ℤ ℤ)} {B : List Column}

theorem seam_room (ps : List (Piece ℤ ℤ)) (Z : List Token) (a b : Token)
    (i : b ∈ (unfoldRow ps).head?) : room Z a b := by
  cases ps with
  | nil => contradiction
  | cons p ps =>
    have e : Sum.inl p.plain = b := Option.some.inj (Option.mem_def.mp i)
    rintro x y _ rfl
    contradiction

theorem trace_pieces (u : Bool) (h : Valid ps) (q : Window B)
    (e : (ps.flatMap columns).length = B.length) :
    Trace (unfoldRow ps) (path u (ps.flatMap columns) B) := by
  induction ps generalizing B with
  | nil => exact ⟨List.Sublist.refl _,fun _ => .nil⟩
  | cons p ps ih =>
    let l := (columns p).length
    have a : l ≤ B.length := by simp only [List.flatMap_cons,List.length_append] at e; unfold l; omega
    have b : (columns p).length = (B.take l).length := by rw [List.length_take,min_eq_left a]
    have c : (ps.flatMap columns).length = (B.drop l).length := by
      simp only [List.flatMap_cons,List.length_append] at e
      rw [List.length_drop]
      unfold l
      omega
    have w : Window (B.take l ++ B.drop l) := by rwa [List.take_append_drop]
    have f := trace_piece p (h p List.mem_cons_self) u w.prefix b
    have g := ih (fun x j => h x (List.mem_cons_of_mem _ j)) w.suffix c
    rw [path,List.flatMap_cons,← List.take_append_drop l B,List.zipWith_append b]
    exact f.append g fun x _ y => seam_room ps _ x y

theorem chain_rotation {α : Type} {R : α → α → Prop} {L M : List α}
    (h : (L++L).IsChain R) (p : List.IsRotated L M) : M.IsChain R := by
  obtain ⟨U,V,rfl,rfl⟩ := rotation_cut p
  exact h.infix ⟨U,V,by simp [List.append_assoc]⟩

theorem sub_rotation {α : Type} {L M Z : List α} (p : List.IsRotated L M)
    (s : Z.Sublist M) : ∃ Q, List.IsRotated Z Q ∧ Q.Sublist L := by
  obtain ⟨U,V,rfl,rfl⟩ := rotation_cut p
  obtain ⟨A,C,rfl,a,c⟩ := List.sublist_append_iff.mp s
  exact ⟨_,List.isRotated_append,c.append a⟩

theorem trace_rows {C T : Finset ℤ} (u : Bool) (h : 0 < net (ordered C T))
    (q : Window B) (e : (row (ordered C T)).length = B.length) :
    let Z := path u (row (ordered C T)) B
    oneTurn site Z ∧ (ordered C T).IsChain (room Z) := by
  have f := trace_pieces u (pieces_ok h).1 q e
  have p := circular h
  obtain ⟨Q,r,s⟩ := sub_rotation p f.sub
  have a : ((ordered C T).map site).Pairwise (· < ·) := by
    rw [last_order]
    exact (C ∪ T).sortedLT_sort.pairwise
  have n := List.Nodup.of_map site a.nodup
  have b := f.safe (p.nodup_iff.mp n)
  refine ⟨⟨Q,r,List.pairwise_map.mp (a.sublist (s.map site))⟩,?_⟩
  exact chain_rotation (b.append b fun x _ y => seam_room _ _ x y) p.symm

end SquareFold.Alignment
