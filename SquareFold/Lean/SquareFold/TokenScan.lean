module

public import SquareFold.TokenCut

/-! Scan backwards. The residual prefix contains no surviving
center. A new center survives precisely when this prefix has
zero excess of partners. Each survivor starts a balanced run. -/
@[expose] public section
namespace SquareFold.Alignment

variable {α β : Type}

structure Piece (α β : Type) where
  plain : α
  run : List (α ⊕ β)

def tokens (p : Piece α β) := Sum.inl p.plain :: p.run
def unfoldRow (ps : List (Piece α β)) := ps.flatMap tokens

def Balanced (L : List (α ⊕ β)) := Good L ∧ net L = 0
def Valid (ps : List (Piece α β)) := ∀ p ∈ ps, Balanced p.run

def scan : List (α ⊕ β) → List (α ⊕ β) × List (Piece α β)
  | [] => ([],[])
  | .inr y::L =>
    let p := scan L
    (.inr y::p.1,p.2)
  | .inl x::L =>
    let p := scan L
    if net p.1 = 0 then ([],⟨x,p.1⟩::p.2) else (.inl x::p.1,p.2)

def Residue (R : List (α ⊕ β)) := ∀ A B, R=A++B → net R ≤ net A

variable {R : List (α ⊕ β)} {ps : List (Piece α β)}

theorem Residue.nil : Residue ([] : List (α ⊕ β)) := by
  intro A B h
  rw [(List.append_eq_nil_iff.mp h.symm).1]
  exact Int.le_refl _

theorem Residue.low (h : Residue R) : net R ≤ 0 := h [] R rfl

theorem Residue.push (h : Residue R) (t : α ⊕ β) (e : net (t::R) ≤ 0) :
    Residue (t::R) := by
  intro A B q
  cases A with
  | nil => exact e
  | cons a A =>
    obtain ⟨rfl,u⟩ := List.cons.inj q
    rw [net_cons,net_cons t A]
    have := h _ _ u
    omega

theorem Residue.done (h : Residue R) (e : net R = 0) : Balanced R :=
  ⟨fun A B u => e ▸ h A B u,e⟩

theorem Valid.more (h : Valid ps) (q : Balanced R) (x : α) :
    Valid (⟨x,R⟩::ps) := by
  intro p i
  rcases List.mem_cons.mp i with rfl|j
  · exact q
  exact h _ j

theorem Valid.net (h : Valid ps) : Alignment.net (unfoldRow ps) = ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have z := (h p (List.mem_cons_self)).2
    have := ih (fun q i => h q (List.mem_cons_of_mem _ i))
    change Alignment.net (tokens p ++ unfoldRow ps) = _
    rw [net_append,tokens,net_x,List.length_cons]
    omega

theorem scan_ok (L : List (α ⊕ β)) :
    L=(scan L).1 ++ unfoldRow (scan L).2 ∧ Residue (scan L).1 ∧ Valid (scan L).2 := by
  induction L with
  | nil => exact ⟨rfl,.nil,fun p i => (List.not_mem_nil i).elim⟩
  | cons t L ih =>
    obtain ⟨e,r,h⟩ := ih
    have := r.low
    cases t with
    | inr y =>
      rw [scan]
      exact ⟨congrArg (Sum.inr y :: ·) e,r.push _ (by rw [net_y]; omega),h⟩
    | inl x =>
      rw [scan]
      split
      · rename_i z
        exact ⟨congrArg (Sum.inl x :: ·) e,.nil,h.more (r.done z) x⟩
      exact ⟨congrArg (Sum.inl x :: ·) e,r.push _ (by rw [net_x]; omega),h⟩

theorem scan_good (h : Good R) :
    Balanced (scan R).1 ∧ Valid (scan R).2 ∧ net R = (scan R).2.length := by
  obtain ⟨e,r,v⟩ := scan_ok R
  have := h _ _ e
  have z := r.done (by have := r.low; omega)
  refine ⟨z,v,?_⟩
  have q := congrArg net e
  rw [net_append,z.2,v.net] at q
  omega

end SquareFold.Alignment
