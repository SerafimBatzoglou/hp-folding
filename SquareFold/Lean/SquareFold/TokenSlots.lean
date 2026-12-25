module

public import SquareFold.TokenOrdinal

/-! A plain slot has rank zero. A marked run pairs the two lists
by ordinal and numbers the columns starting at one. -/
@[expose] public section
namespace SquareFold.Alignment

structure Slot (α β : Type) where
  center : α
  partner : Option β
  rank : ℕ
deriving Repr

variable {α β : Type} {L : List (α ⊕ β)} {p : Piece α β} {ps : List (Piece α β)}

def marks (L : List (α ⊕ β)) : List (Slot α β) :=
  ((xs L).zip (ys L)).zipIdx 1 |>.map fun z => ⟨z.1.1,some z.1.2,z.2⟩

def columns (p : Piece α β) : List (Slot α β) :=
  ⟨p.plain,none,0⟩::marks p.run

def row (L : List (α ⊕ β)) := (pieces L).flatMap columns

theorem Balanced.centerList (h : Balanced L) : (marks L).map Slot.center = xs L := by
  rw [marks,List.map_map]
  change (((xs L).zip (ys L)).zipIdx 1).map (Prod.fst ∘ Prod.fst) = _
  rw [← List.map_map,List.zipIdx_map_fst,List.map_fst_zip h.eq.le]

theorem Balanced.partnerList (h : Balanced L) :
    (marks L).filterMap Slot.partner = ys L := by
  rw [marks,List.filterMap_map]
  change (((xs L).zip (ys L)).zipIdx 1).filterMap (some ∘ (Prod.snd ∘ Prod.fst)) = _
  rw [List.filterMap_eq_map,← List.map_map,List.zipIdx_map_fst,List.map_snd_zip h.eq.ge]

theorem Valid.lists (h : Valid ps) :
    (ps.flatMap columns).map Slot.center = xs (unfoldRow ps) ∧
    (ps.flatMap columns).filterMap Slot.partner = ys (unfoldRow ps) := by
  induction ps with
  | nil => exact ⟨rfl,rfl⟩
  | cons p ps ih =>
    obtain ⟨l,r⟩ := ih (fun q i => h _ (List.mem_cons_of_mem _ i))
    have m := h p List.mem_cons_self
    change ((columns p ++ ps.flatMap columns).map Slot.center =
      xs (tokens p ++ unfoldRow ps)) ∧
      ((columns p ++ ps.flatMap columns).filterMap Slot.partner = ys (tokens p ++ unfoldRow ps))
    have ex (A B : List (α ⊕ β)) : xs (A++B)=xs A++xs B := List.filterMap_append
    have ey (A B : List (α ⊕ β)) : ys (A++B)=ys A++ys B := List.filterMap_append
    rw [List.map_append,List.filterMap_append,l,r,ex,ey,columns,List.map_cons,m.centerList]
    have q : (⟨p.plain,none,0⟩::marks p.run).filterMap Slot.partner = ys p.run := m.partnerList
    rw [q]
    exact ⟨rfl,rfl⟩

theorem rows (h : 0 < net L) :
    List.IsRotated (xs L) ((row L).map Slot.center) ∧
    List.IsRotated (ys L) ((row L).filterMap Slot.partner) := by
  obtain ⟨a,b⟩ := (pieces_ok h).1.lists
  rw [row,a,b]
  exact ⟨xs_cycle h,ys_cycle h⟩

theorem totals (h : 0 < net L) :
    (row L).length = (xs L).length ∧ ((row L).filterMap Slot.partner).length = (ys L).length := by
  obtain ⟨i,j⟩ := rows h
  exact ⟨by simpa only [List.length_map] using i.perm.length_eq.symm,j.perm.length_eq.symm⟩

theorem mark_at {i : ℕ} (m : i < (marks L).length) :
    (marks L)[i].rank = i+1 ∧ (xs L)[i]? = some (marks L)[i].center ∧
      (ys L)[i]? = (marks L)[i].partner ∧ (marks L)[i].partner.isSome = true := by
  unfold marks at *
  simp only [List.getElem_map,List.getElem_zipIdx,List.getElem_zip]
  simp only [List.length_map,List.length_zipIdx,List.length_zip] at m
  rw [List.getElem?_eq_getElem (by omega),List.getElem?_eq_getElem (by omega)]
  exact ⟨Nat.add_comm _ _,rfl,rfl,rfl⟩

theorem marked_count (h : 0 < net L) :
    (row L).countP (fun r => r.partner.isSome) = (ys L).length := by
  rw [← List.length_filterMap_eq_countP]
  exact (totals h).2

end SquareFold.Alignment
