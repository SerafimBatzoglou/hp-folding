module

public import FccHP.Stitch

/-! The exact compiler assembly with all original subwalks and
no new H sites. No outgoing spacer is added at the last strand. -/
@[expose] public section
namespace FccHP.Route
variable {n k L : ℕ} {w : Word} {B : ℤ} {a b x : Site}

variable {q r M : ℕ} {A : Alphabet q r M}

theorem assemble_walk (xs : Fin (n+1) → List (Tag q))
    (S : ∀ i, Strand (A.strand (xs i))) {F : Gaps S L} (ok : Apart S F) :
    ∃ f : Fold (A.assemble (L-1) (List.ofFn xs)), Whole S F f := by
  induction n with
  | zero =>
    rw [List.ofFn_succ,List.ofFn_zero,A.assemble_one]
    refine ⟨(S 0).walk,(S 0).pins,?_,?_,?_⟩
    · intro i
      rw [show i = 0 by omega]
      exact ⟨Finset.Subset.refl _,Finset.Subset.refl _,fun _ => Finset.Subset.refl _⟩
    · exact fun _ m => .inl ⟨0,m⟩
    · exact fun _ m => ⟨0,m⟩
  | succ n ih =>
    obtain ⟨g,h⟩ := ih (fun i => xs i.succ) (suffix S) ok.rest
    have glued := h.prepend ok
    rw [List.ofFn_succ,List.ofFn_succ,A.assemble_step]
    rw [List.ofFn_succ] at glued
    exact glued

theorem Spread.assemble (xs : Fin n → List (Tag q)) (S : ∀ i, Strand (A.strand (xs i)))
    (h : Spread B S) (eq : (L : ℤ) = 100000*B) (hn : 0 < n) :
    ∃ f : Fold (A.assemble (L-1) (List.ofFn xs)),
      (∀ i, (S i).walk.Subwalk f) ∧ (∀ x ∈ f.black, ∃ i, x ∈ (S i).walk.black) := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨F,ok⟩ := h.gaps eq
    obtain ⟨f,g⟩ := assemble_walk xs S ok
    exact ⟨f,g.sub,g.black⟩

end FccHP.Route
