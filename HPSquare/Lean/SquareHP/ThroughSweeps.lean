module

public import SquareHP.RoundTrip

/-! Connect the westward interval after an object to the westward
    interval before the next object. Their horizontal projections
    may overlap or may occur in either order. -/
@[expose] public section
namespace SquareHP.Draw

def throughSites (S T U : Regions) := mergeSites (mergeSites S T) U

variable {x z c d y u v a b : ℤ} {l n m : ℕ} {A B C : Site → Prop}
  {S T U : Regions}

theorem LoopSpace.start_touch (g : LoopSpace x z c d y u v B T)
    (f : closedSpan x a (westPort x y) (westPort a y) A S)
    (w : a < z) (h : y+10 < u) (sep : ∀ p, A p → B p → False) :
    Touch S T (westPort x y) := by
  intro r i s j p t k
  obtain ⟨m,l,b,e,_⟩ := f r i p t
  rcases g.room s j p k with q|q|q
  · have v := e (by omega)
    have d := q.2.2.2.2 (by omega)
    simp only [westPort,eastPort,Prod.ext_iff] at v d ⊢
    omega
  · exact (sep p m q.2.2.1).elim
  omega

theorem LoopSpace.end_touch (g : LoopSpace x z c d y u v B T)
    (f : closedSpan b z (westPort b v) (westPort z v) C U)
    (w : x < b) (h : u+10 < v) (sep : ∀ p, B p → C p → False) :
    Touch T U (westPort z v) := by
  intro r i s j p t k
  obtain ⟨m,l,b,_,e⟩ := f s j p k
  rcases g.room r i p t with q|q|q
  · omega
  · exact (sep p q.2.2.1 m).elim
  have v := e (by omega)
  have d := q.2.2.2.2 (by omega)
  simp only [westPort,eastPort,Prod.ext_iff] at v d ⊢
  omega

theorem through_sweeps (ord : x < z) (w : c+10 < x) (e : z+10 < d)
    (h : y+10 < u) (k : u+10 < v) (left : a < z) (right : x < b)
    (r : Across x a y l A) (s : Across x z u n B) (t : Across b z v m C)
    (ab : ∀ p, A p → B p → False) (bc : ∀ p, B p → C p → False)
    (ac : ∀ p, A p → C p → False) :
    ∃ S T U, Bundle (westPort a y) (westPort b v)
      (fun _ => l+loopLength x z c d y v n+m) (throughSites S T U) ∧
      closedSpan x a (westPort x y) (westPort a y) A S ∧
      LoopSpace x z c d y u v B T ∧
      closedSpan b z (westPort b v) (westPort z v) C U := by
  obtain ⟨S,p,f⟩ := r.backward
  obtain ⟨T,q,g⟩ := round_trip ord w e h k s
  obtain ⟨U,o,i⟩ := t.backward
  refine ⟨S,T,U,((p.join q (g.start_touch f left h ab)).join o ?_),f,g,i⟩
  intro r j s d p a b
  rcases a with a|a
  · exact (ac p (f r j p a).1 (i s d p b).1).elim
  exact g.end_touch i right k bc r j s d p a b

end SquareHP.Draw
