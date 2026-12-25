module

public import SquareHP.Lift

/-! In any nonempty contact component its degree-two sites, if any,
    occur together on one path, with no other sites interspersed. -/
@[expose] public section
namespace SquareHP.Fold
open SimpleGraph SimpleGraph.Walk
variable {w : Word} (f : Fold w) {i j u v : HPos w}

theorem no_third (cap : Capped w) {z : HPos w} (a : f.graph.Adj u i)
    (b : f.graph.Adj u j) (c : f.graph.Adj u z) (ne : i ≠ j) : z = i ∨ z = j := by
  have pair : ({i.val,j.val} : Finset (Idx w)) = f.mates u.val := by
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset a (Finset.singleton_subset_iff.mpr b)
    · rw [Finset.card_pair (fun e => ne (Subtype.ext e))]
      exact f.degree_le cap u.property
  have h : z.val ∈ f.mates u.val := c
  rw [← pair,Finset.mem_insert,Finset.mem_singleton] at h
  exact h.imp Subtype.ext Subtype.ext

theorem exit_end (cap : Capped w) (p : f.graph.Walk i j) (simple : p.IsPath)
    (hu : u ∈ p.support) (out : v ∉ p.support) (a : f.graph.Adj u v) : u = i ∨ u = j := by
  induction p with
  | nil => simp at hu; exact Or.inl hu
  | @cons i x j g p ih =>
    obtain ⟨hp,fresh⟩ := (cons_isPath_iff g p).mp simple
    rw [support_cons,List.mem_cons] at hu out
    rcases hu with rfl|mem
    · exact Or.inl rfl
    rcases ih hp mem (fun h => out (.inr h)) with rfl|last
    · cases p with
      | nil => exact Or.inr rfl
      | @cons _ y _ t q =>
        have hy : y ∈ (cons t q).support := by simp
        have ne : i ≠ y := fun e => fresh (e.symm ▸ hy)
        rcases f.no_third cap g.symm t a ne with e|e
        · exact False.elim (out (.inl e))
        · exact False.elim (out (.inr (e.symm ▸ hy)))
    · exact Or.inr last

theorem all_full (cap : Capped w) (p : f.graph.Walk i j) (simple : p.IsPath)
    (first : f.Full i) (last : f.Full j) : ∀ a ∈ p.support, f.Full a := by
  induction p with
  | nil => simpa using first
  | @cons i v j g p ih =>
    obtain ⟨sp,fr⟩ := (cons_isPath_iff g p).mp simple
    intro a ha
    rcases List.mem_cons.mp ha with rfl|m
    · exact first
    · exact ih sp (f.next_full cap p g fr last) last a m

theorem closed_mem (cap : Capped w) (S : List (HPos w))
    (closed : ∀ a ∈ S, ∀ b, f.graph.Adj a b → f.Full b → b ∈ S)
    (p : f.graph.Walk i j) (simple : p.IsPath) (start : i ∈ S) (last : f.Full j) : j ∈ S := by
  induction p with
  | nil => exact start
  | @cons i v j g p ih =>
    obtain ⟨sp,fr⟩ := (cons_isPath_iff g p).mp simple
    exact ih sp (closed _ start _ g (f.next_full cap p g fr last)) last

theorem full_path (cap : Capped w) (c : f.graph.ConnectedComponent)
    (existsFull : ∃ x, f.Full x ∧ f.graph.connectedComponentMk x = c) :
    ∃ i j, ∃ p : f.graph.Walk i j, p.IsPath ∧ f.Full i ∧ f.Full j ∧
      ∀ z, z ∈ p.support ↔ f.Full z ∧ f.graph.connectedComponentMk z = c := by
  let L := {n | ∃ i j, ∃ p : f.graph.Walk i j, p.IsPath ∧ f.Full i ∧ f.Full j ∧
      f.graph.connectedComponentMk i = c ∧ p.length = n}
  have finite : L.Finite := Set.Finite.subset (Set.finite_le_nat (Nat.card (HPos w)))
    fun _ ⟨_,_,_,hp,_,_,_,hn⟩ => hn ▸ hp.length_lt_natCard.le
  obtain ⟨x,dx,cx⟩ := existsFull
  obtain ⟨_,⟨i,j,p,h,di,dj,ci,rfl⟩,long⟩ :=
    finite.exists_maximal ⟨0,⟨x,x,.nil,by simp,dx,dx,cx,rfl⟩⟩
  have closed : ∀ a ∈ p.support, ∀ b, f.graph.Adj a b → f.Full b → b ∈ p.support := by
    intro a ha b adj db
    by_contra out
    rcases f.exit_end cap p h ha out adj with rfl|rfl
    · have cb := (ConnectedComponent.connectedComponentMk_eq_of_adj adj.symm).trans ci
      have := long ⟨b,j,.cons adj.symm p,h.cons out,db,dj,cb,rfl⟩
      simp at this
    · have cj := (ConnectedComponent.sound p.reachable).symm.trans ci
      have cb := (ConnectedComponent.connectedComponentMk_eq_of_adj adj.symm).trans cj
      have rev : b ∉ p.reverse.support := by simpa using out
      have := long ⟨b,i,.cons adj.symm p.reverse,h.reverse.cons rev,db,di,cb,rfl⟩
      simp at this
  refine ⟨i,j,p,h,di,dj,fun z => ⟨fun hz => ?_,?_⟩⟩
  · obtain ⟨q,_,_,_,_⟩ := h.mem_support_iff_exists_append.mp hz
    exact ⟨f.all_full cap p h di dj _ hz,(ConnectedComponent.sound q.reachable).symm.trans ci⟩
  · rintro ⟨dz,cz⟩
    obtain ⟨q,hq⟩ := (ConnectedComponent.exact (ci.trans cz.symm)).exists_isPath
    exact f.closed_mem cap p.support closed q hq p.start_mem_support dz

end SquareHP.Fold
