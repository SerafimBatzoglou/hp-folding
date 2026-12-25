module

public import FccHP.Divide

/-! The two interval refinements used inside the compiler. -/
@[expose] public section
namespace FccHP
variable {w : Word} {o e a b c d n m q k M : ℕ} {L : Alphabet q k M}
  {I J : Type} {x : Idx w}

theorem Divide.refine {parts : I → Word} {off : I → ℕ} (h : Divide w o e parts off)
    (inner : I → J → Word)
    {sub : I → J → ℕ}
    (rows : ∀ i, Divide w (off i) (off i+(parts i).length) (inner i) (sub i)) :
    Divide w o e (fun z : I × J => inner z.1 z.2) (fun z => sub z.1 z.2) := by
  refine ⟨fun z => (rows _).enclosed z.2,
    fun z => (h.low _).trans ((rows _).low z.2),
    fun z => ((rows _).high z.2).trans (h.high _),?_,?_⟩
  · rintro ⟨i,j⟩ ⟨u,v⟩ ne
    by_cases eq : i = u
    · subst u
      exact (rows i).sep j v (fun e => ne (by rw [e]))
    rcases h.sep _ _ eq with left|right
    · exact .inl (((rows i).high j).trans (left.trans ((rows u).low v)))
    · exact .inr (((rows u).high v).trans (right.trans ((rows i).low j)))
  · intro x lo hi mid
    obtain ⟨i,l,r⟩ := h.cover x lo hi mid
    obtain ⟨j,hj⟩ := (rows i).cover x l r mid
    exact ⟨(i,j),hj⟩

theorem divide_stream (xs : Fin n → List (Tag q))
    (h : Enclosed w o (L.strand (List.ofFn xs).flatten)) :
    Divide w o (o+(L.strand (List.ofFn xs).flatten).length)
      (fun i => L.strand (xs i)) (offsets 0 o (fun i => L.strand (xs i))) := by
  induction n generalizing o with
  | zero =>
    simpa using Divide.empty (d := 0) (fun i => L.strand (xs i)) o w
  | succ n ih =>
    rw [List.ofFn_succ,List.flatten_cons,Alphabet.strand_append] at h ⊢
    rw [List.length_append,← Nat.add_assoc]
    have rest := ih (fun i => xs i.succ) (h.right (L.strand_ends _))
    rw [show offsets 0 o (fun i => L.strand (xs i)) = Fin.cases (motive := fun _ => ℕ) o
      (offsets 0 (o+(L.strand (xs 0)).length) (fun i => L.strand (xs i.succ))) by
        funext i; rw [offsets]; rfl]
    exact Divide.cons (h.left (L.strand_ends _)) le_rfl (Nat.le_add_right _ _)
      (fun _ l r => (Nat.not_lt_of_le l r).elim) rest

end FccHP
