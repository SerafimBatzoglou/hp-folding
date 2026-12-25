module

public import SquareFold.ArcRules

/-! A surviving center cannot have a partner token next in circular
order. If a larger token exists, the circular successor is also
its ordinary successor in the sorted physical inventory. -/
@[expose] public section
namespace SquareFold.Alignment

variable {α β : Type}

theorem rotation_cut {A B : List α} (r : List.IsRotated A B) :
    ∃ U V, A = U++V ∧ B = V++U := by
  obtain ⟨i,h,rfl⟩ := List.isRotated_iff_mod.mp r
  exact ⟨_,_,(List.take_append_drop i A).symm,List.rotate_eq_drop_append_take h⟩

theorem sorted_next {L R : List ℤ} {x y : ℤ} (s : L.Pairwise (· < ·))
    (r : List.IsRotated L (x::R)) (m : y ∈ L) (a : x < y) :
    ∃ z T, R = z::T ∧ x < z ∧ z ≤ y := by
  have step {S : List ℤ} (p : (x::S).Pairwise (· < ·)) (i : y ∈ x::S) :
      ∃ z T, S = z::T ∧ x < z ∧ z ≤ y := by
    have j := (List.mem_cons.mp i).resolve_left a.ne'
    cases S with
    | nil => simp at j
    | cons z T =>
      obtain ⟨b,c⟩ := List.pairwise_cons.mp p
      refine ⟨z,T,rfl,b z List.mem_cons_self,?_⟩
      rcases List.mem_cons.mp j with rfl|h
      · exact le_rfl
      exact ((List.pairwise_cons.mp c).1 y h).le
  obtain ⟨U,V,rfl,e⟩ := rotation_cut r
  cases V with
  | nil =>
    simp only [List.append_nil,List.nil_append] at m s e
    rw [← e] at s m
    exact step s m
  | cons z V =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj e
    obtain ⟨_,p,b⟩ := List.pairwise_append.mp s
    have i : y ∈ x::V := (List.mem_append.mp m).resolve_left fun j =>
      (not_lt_of_ge a.le) (b y j x List.mem_cons_self)
    obtain ⟨u,T,rfl,l,g⟩ := step p i
    exact ⟨u,T++U,rfl,l,g⟩

theorem plain_successor {L : List (α ⊕ β)} (h : 0 < net L)
    {p : Piece α β} (m : p ∈ pieces L) :
    ∃ R, List.IsRotated L (.inl p.plain :: R) ∧
      (R = [] ∨ ∃ z T, R = .inl z :: T) := by
  obtain ⟨U,V,e⟩ := List.mem_iff_append.mp m
  have r := circular h
  rw [e,unfoldRow,List.flatMap_append,List.flatMap_cons] at r
  have q := r.trans List.isRotated_append
  simp only [tokens,List.cons_append,List.append_assoc] at q
  refine ⟨_,q,?_⟩
  have b := (pieces_ok h).1 p m
  cases f : p.run with
  | nil =>
    simp only [List.nil_append,← List.flatMap_append]
    cases V++U with
    | nil => exact .inl rfl
    | cons x T => exact .inr ⟨x.plain,_,rfl⟩
  | cons t T =>
    cases t with
    | inl x => exact .inr ⟨x,_,rfl⟩
    | inr y =>
      have u := b.1 [.inr y] T f
      rw [net_y,net_nil] at u
      omega

end SquareFold.Alignment
