module

public import SquareFold.PlainPlan

/-! Select tokens in circular order, excluding a selected center
immediately followed by a selected partner token. -/
@[expose] public section
namespace SquareFold.Alignment

abbrev Token := ℤ ⊕ ℤ

def room (Z : List Token) (a b : Token) : Prop :=
  ∀ x y : ℤ, a = .inl x → b = .inr y → a ∈ Z → b ∈ Z → False

structure Trace (L Z : List Token) : Prop where
  sub : Z.Sublist L
  safe : L.Nodup → L.IsChain (room Z)

variable {A B L U V Z : List Token}

theorem chain_local {R S : Token → Token → Prop} (h : L.IsChain R)
    (p : ∀ a ∈ L, ∀ b ∈ L, R a b → S a b) : L.IsChain S := by
  apply List.isChain_iff_forall_rel_of_append_cons_cons.mpr
  intro a b P Q e
  exact p a (by rw [e]; simp) b (by rw [e]; simp)
    (List.isChain_iff_forall_rel_of_append_cons_cons.mp h e)

theorem Trace.extend (t : Trace L Z) (h : L.Nodup) (s : ∀ x ∈ L, x ∈ U → x ∈ Z) :
    L.IsChain (room U) :=
  chain_local (t.safe h) fun a i b j f x y l r u v =>
    f x y l r (s a i u) (s b j v)

theorem Trace.append (p : Trace A U) (q : Trace B V)
    (join : ∀ a ∈ A.getLast?, ∀ b ∈ B.head?, room (U++V) a b) :
    Trace (A++B) (U++V) := by
  refine ⟨p.sub.append q.sub,fun n => ?_⟩
  obtain ⟨a,b,z⟩ := List.nodup_append.mp n
  have s := p.extend (U := U++V) a fun x i m =>
    (List.mem_append.mp m).resolve_right fun j => z _ i _ (q.sub.subset j) rfl
  have t := q.extend (U := U++V) b fun x i m =>
    (List.mem_append.mp m).resolve_left fun j => z _ (p.sub.subset j) _ i rfl
  exact s.append t join

theorem trace_left {X : List ℤ} (p : (X.map Sum.inl).Sublist L) :
    Trace L (X.map Sum.inl) := by
  refine ⟨p,fun _ => List.isChain_iff_forall_rel_of_append_cons_cons.mpr ?_⟩
  intro a b _ _ _ x y _ rfl _ h
  simp at h

theorem trace_right {Y : List ℤ} (p : (Y.map Sum.inr).Sublist L) :
    Trace L (Y.map Sum.inr) := by
  refine ⟨p,fun _ => List.isChain_iff_forall_rel_of_append_cons_cons.mpr ?_⟩
  intro a b _ _ _ x y rfl _ h
  simp at h

theorem trace_gap {X Y : List ℤ} (a : (X.map Sum.inl).Sublist A)
    (b : (Y.map Sum.inr).Sublist B) (g : Token) :
    Trace (A++g::B) (X.map Sum.inl ++ Y.map Sum.inr) := by
  have j := trace_right (b.cons g)
  refine ⟨a.append j.sub,fun n => ?_⟩
  have ng : g ∉ X.map Sum.inl ++ Y.map Sum.inr := by
    obtain ⟨_,u,v⟩ := List.nodup_append.mp n
    intro m
    rcases List.mem_append.mp m with l|r
    · exact v _ (a.subset l) g List.mem_cons_self rfl
    exact (List.nodup_cons.mp u).1 (b.subset r)
  apply (Trace.append (trace_left a) j ?_).safe n
  intro _ _ y e _ _ _ _ _ m
  have : g = y := Option.some.inj (Option.mem_def.mp e)
  exact ng (this.symm ▸ m)

end SquareFold.Alignment
