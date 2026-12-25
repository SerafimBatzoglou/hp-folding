module

public import FccHP.TraceJoin

/-! The one-visit trace. Reversing travel swaps the exposed tips
and leaves the chronological row and its center unchanged. -/
@[expose] public section
namespace FccHP.Alphabet
variable {w : Word} {q k M l r m o e u v i j s a b c d : ℕ} {L : Alphabet q k M}
  {tag : ℕ → Tag q} {A B C : ℕ → Idx w}

theorem trace_single {x : Tag q} (h : VisitAt w L o x) (eq : e = o+(L.visit x).length)
    (first : L.Port h.mid (tag s).flip i) (last : L.Port h.mid (tag s) j) :
    L.Trace tag s (s+1) o e i j (fun _ => h.mid) := by
  have pos := L.visit_pos x
  refine ⟨by omega,by omega,⟨fun _ _ _ => h.center,fun _ _ _ => by omega⟩,?_,?_,first,?_⟩
  · intro t lo hi
    rw [show t = s by omega,eq]
    obtain ⟨p,leg,_⟩ := last
    exact ⟨h.mid_between.1,h.mid_between.2,h.center,p,leg⟩
  · intro z lo hi mid
    rw [eq] at hi
    exact ⟨s,le_rfl,by omega,(h.inspect lo hi).2.mp mid⟩
  · rw [Nat.add_sub_cancel]; exact last

def Render (L : Alphabet q k M) (tag : ℕ → Tag q) (l r : ℕ) (rev : Bool)
    (xs : List (Tag q)) :=
  ∀ {w : Word} {o : ℕ}, Enclosed w o (L.strand xs) →
    let e := o+(L.strand xs).length
    ∃ A : ℕ → Idx w, L.Trace tag l r o e (if rev then e-1 else o)
      (if rev then o else e-1) A

theorem render_one (L : Alphabet q k M) (tag : ℕ → Tag q) (s : ℕ) :
    L.Render tag s (s+1) false [tag s] := by
  intro w o h
  have visit := h.at_head
  obtain ⟨x,y,g,p,l,t⟩ := visit.legs
  refine ⟨_,trace_single visit (by simp) ⟨_,g,l⟩ ⟨_,p,?_⟩⟩
  simp only [Bool.false_eq_true,ite_false,strand_cons,strand_nil,List.append_nil]
  omega

theorem render_back (L : Alphabet q k M) (tag : ℕ → Tag q) (s : ℕ) :
    L.Render tag s (s+1) true [(tag s).flip] := by
  intro w o h
  have visit := h.at_head
  obtain ⟨x,y,g,p,l,t⟩ := visit.legs
  rw [Tag.flip_flip] at g
  refine ⟨_,trace_single visit (by simp) ⟨_,p,?_⟩ ⟨_,g,l⟩⟩
  simp only [ite_true,strand_cons,strand_nil,List.append_nil]
  omega

end FccHP.Alphabet
