module

public import HP3D.Reach

/-! Length adjustment with a fixed turn budget. The rung can be a
diagonal, so both parities of the requested length are possible. -/
@[expose] public section
namespace HP3D.Grid

structure Rail (p : Track) : Prop where
  inj : Function.Injective p
  step : ∀ i, Step (p i) (p (i+1))
  line : ∃ d, ∀ i, p (i+1) = p i + d

variable {p q : Track} {x y : Cell} {s : Set Cell}

theorem Rail.forward (h : Rail p) (a : ℕ) :
    Wire (Set.range p) (p 0) (p a) a 1 := by
  obtain ⟨d,e⟩ := h.line
  exact ⟨p,⟨rfl,rfl,fun i _ => ⟨i,rfl⟩,fun i _ => h.step i⟩,
    fun _ _ _ _ eq => h.inj eq, steps_line _ _ d (fun i _ => e i)⟩

theorem Rail.backward (h : Rail p) (a : ℕ) :
    Wire (Set.range p) (p a) (p 0) a 1 := by
  have t : Trace (Set.range p) (p 0) (p a) a p :=
    ⟨rfl,rfl,fun i _ => ⟨i,rfl⟩,fun i _ => h.step i⟩
  refine ⟨_,t.reverse,?_,?_⟩
  · intro i hi j hj eq
    have := h.inj eq
    omega
  obtain ⟨d,e⟩ := h.line
  apply steps_line _ _ (-d)
  intro i hi
  rw [show a-i = a-(i+1)+1 by omega,e,add_neg_cancel_right]

theorem Wire.edge (h : Step x y) (ne : x ≠ y) : Wire {x,y} x y 1 1 := by
  let w : Track := fun i => if i = 0 then x else y
  refine ⟨w,⟨rfl,rfl,?_,?_⟩,?_,steps_any _ _⟩
  · intro i _
    by_cases hi : i = 0 <;> simp [w,hi]
  · intro i hi
    have : i = 0 := by omega
    subst i
    exact h
  intro i hi j hj e
  simp only [w] at e
  split at e <;> split at e <;> first | omega | contradiction | exact False.elim (ne e.symm)

theorem connect_rails (a : Rail p) (b : Rail q) (apart : ∀ i j, p i ≠ q j)
    (i j : ℕ) (h : Step (p i) (q j)) :
    Wire (Set.range p ∪ Set.range q) (p 0) (q 0) (i+1+j) 3 := by
  have left := (a.forward i).append (Wire.edge h (apart i j)) (by
    rintro _ ⟨k,rfl⟩ hd
    exact (Set.mem_insert_iff.mp hd).resolve_right (apart k j))
  have right := left.append (b.backward j) (by
    rintro _ hd ⟨k,rfl⟩
    rcases hd with ⟨l,e⟩|e
    · exact False.elim (apart _ _ e)
    exact (Set.mem_insert_iff.mp e).resolve_left (Ne.symm (apart i k)))
  refine right.mono ?_ le_rfl
  rintro d ((h|h)|h)
  · exact .inl h
  · rcases Set.mem_insert_iff.mp h with rfl|e
    · exact .inl ⟨_,rfl⟩
    exact .inr ⟨j,(Set.mem_singleton_iff.mp e).symm⟩
  exact .inr h

theorem ladder (a : Rail p) (b : Rail q) (apart : ∀ i j, p i ≠ q j)
    (rung : ∀ i, Step (p i) (q i))
    (diagonal : ∀ i, Step (p (i+1)) (q i) ∨ Step (p i) (q (i+1)))
    (n : ℕ) (hn : 0 < n) :
    Wire (Set.range p ∪ Set.range q) (p 0) (q 0) n 3 := by
  let m := (n-1)/2
  by_cases eq : n = m+1+m
  · rw [eq]
    exact connect_rails a b apart _ _ (rung m)
  rcases diagonal m with h|h
  · rw [show n = m+1+1+m by omega]
    exact connect_rails a b apart _ _ h
  rw [show n = m+1+(m+1) by omega]
  exact connect_rails a b apart _ _ h

end HP3D.Grid
