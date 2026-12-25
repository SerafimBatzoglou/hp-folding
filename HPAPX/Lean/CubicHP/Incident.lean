module

public import CubicHP.Address

/-! Find the exact gate incident to a physical triple face, in either
    orientation. This is the converse needed to compare adjacent lanes. -/
@[expose] public section
namespace CubicHP.Spell
open Letter

variable {g m : ℕ} {ss : List Strand}

/-- An occurrence, independent of the values of other gates or strands. -/
structure Event (g m : ℕ) (ss : List Strand) where
  pre : List Strand
  s : Strand
  post : List Strand
  l : List ℕ
  q : ℕ
  r : List ℕ
  strand : ss = pre ++ s::post
  gates : s.gates = l ++ q::r

namespace Event
variable (e : Event g m ss)

def base := offset g m e.pre e.s + span e.l

theorem at_gate : At (word g m ss) e.base (e.q::e.r) := by
  apply At.skip
  have h := located g m e.pre e.s e.post
  rw [← e.strand,e.gates] at h
  exact h

theorem terminals :
    ∃ i j : Idx (word g m ss), i.val = e.base+3 ∧ j.val = e.base+(6+5*e.q)+1 ∧
      Tip i ∧ Tip j ∧ Reading i e.q j ∧ Reading j e.q i := e.at_gate.read

def left : Idx (word g m ss) :=
  ⟨e.base+3,by obtain ⟨i,_,h,_⟩ := e.terminals; rw [← h]; exact i.isLt⟩

def right : Idx (word g m ss) :=
  ⟨e.base+(6+5*e.q)+1,by obtain ⟨_,j,_,h,_⟩ := e.terminals; rw [← h]; exact j.isLt⟩

theorem read : Tip e.left ∧ Tip e.right ∧ Reading e.left e.q e.right ∧
    Reading e.right e.q e.left := by
  obtain ⟨i,j,a,b,h⟩ := e.terminals
  rw [show i = e.left from Fin.ext a,show j = e.right from Fin.ext b] at h
  exact h

theorem right_eq : e.right.val = e.left.val + (4+5*e.q) := by
  change e.base+(6+5*e.q)+1 = e.base+3+(4+5*e.q)
  omega

theorem left_level : Address g m ss (e.left.val-1) e.pre e.s e.post e.l (e.q::e.r) :=
  ⟨e.strand,e.gates,rfl⟩

theorem right_level :
    Address g m ss (e.right.val+1) e.pre e.s e.post (e.l++[e.q]) e.r := by
  refine ⟨e.strand,by rw [e.gates,List.append_assoc,List.singleton_append],?_⟩
  rw [span_append,← Nat.add_assoc]
  change e.base+(6+5*e.q)+1+1 = e.base + (6+5*e.q+0) + 2
  omega

theorem member : e.s ∈ ss := by
  have h : e.s ∈ e.pre ++ e.s::e.post := by simp
  rwa [← e.strand] at h

end Event

theorem incident {i j : Idx (word g m ss)} (tip : Terminal i) (mid : Middle j)
    (bond : Along i j) (h : Regular i) :
    ∃ e : Event g m ss, i = e.left ∨ i = e.right := by
  obtain ⟨pre,s,post,l,r,a⟩ := locate_middle mid
  have ix := a.index
  obtain ⟨p,ip,hp⟩ := tip.2
  have ne : j.val ≠ p.val := by
    intro eq
    have v := mem_hs.mp mid.1
    rw [Fin.ext eq,hp] at v
    contradiction
  obtain ⟨_,_,k,b⟩ := h p ip hp
  have ind := b.indices
  have hk := (hot_val _).mpr b.stop
  rcases bond with fwd|rev
  · rcases List.eq_nil_or_concat l with rfl|⟨u,q,rfl⟩
    · exfalso
      rw [show span [] = 0 by rfl] at ix
      have cold := cold_before g m pre s post k.val (by omega)
      rw [← a.strand] at cold
      exact cold hk
    · rw [List.concat_eq_append,span_append] at ix
      let e : Event g m ss := ⟨pre,s,post,u,q,r,a.strand,by
        rw [a.gates,List.concat_eq_append,List.append_assoc,List.singleton_append]⟩
      refine ⟨e,.inr (Fin.ext ?_)⟩
      change i.val = offset g m pre s + span u + (6+5*q) + 1
      rw [show span [q] = 6+5*q by rfl] at ix
      omega
  · cases r with
    | nil =>
      exfalso
      have gq := a.gates
      rw [List.append_nil] at gq
      have cold := cold_after g m pre s post
      rw [← a.strand,gq,show offset g m pre s + span l + 7 = k.val by omega] at cold
      exact cold hk
    | cons q r =>
      let e : Event g m ss := ⟨pre,s,post,l,q,r,a.strand,a.gates⟩
      refine ⟨e,.inl (Fin.ext ?_)⟩
      change i.val = offset g m pre s + span l + 3
      omega

variable {f : Fold (word g m ss)} {x n : Site}

theorem face_event (a : f.Three x n) (c : f.Ready 4 x) :
    ∃ e : Event g m ss, f.pos e.left = x ∨ f.pos e.right = x := by
  obtain ⟨i,hi,rfl⟩ := a.1.occ
  obtain ⟨tip,j,_,bond,_,_,mid,_⟩ := a.triple (syntax_word ..) c.clean
  obtain ⟨e,h⟩ := incident tip mid bond (c.joins i hi (box_refl ..))
  exact ⟨e,h.imp (fun z => congrArg f.pos z.symm) (fun z => congrArg f.pos z.symm)⟩

theorem face_read (a : f.Three x n) (c : f.Ready 50 x) :
    ∃ e : Event g m ss,
      (f.pos e.left = x ∧ f.Alternatives x n (f.pos e.right) e.q) ∨
      (f.pos e.right = x ∧ f.Alternatives x n (f.pos e.left) e.q) := by
  obtain ⟨e,hit⟩ := face_event a c.weaken
  have s := syntax_word g m ss
  have go (i j : Idx (word g m ss)) (h : f.pos i = x) (t : Tip i) (u : Reading i e.q j) :
      f.Alternatives x n (f.pos j) e.q := by
    obtain ⟨v,d,p⟩ := Fold.alternatives s t u (show f.Ready 50 (f.pos i) by rw [h]; exact c)
    rw [h] at d p
    rw [a.1.unique d.1 s (c.clean.here a.1.occ)]
    exact p
  refine ⟨e,?_⟩
  rcases hit with h|h
  · exact .inl ⟨h,go _ _ h e.read.1 e.read.2.2.1⟩
  · exact .inr ⟨h,go _ _ h e.read.2.1 e.read.2.2.2⟩

end CubicHP.Spell
