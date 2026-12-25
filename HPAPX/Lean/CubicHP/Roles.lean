module

public import CubicHP.Turns

/-! Identify exceptional gate types and the parity of their terminals.
    The first strand fixes a common parity convention for all strands. -/
@[expose] public section
namespace CubicHP
open Spell

variable {M w g m B : ℕ} {ss : List Strand}

/-- Either a black data strand, a black-starting supply program, or
    a white idle strand. No identification by string equality is needed. -/
def Roles (B : ℕ) (ss : List Strand) :=
  ∀ s ∈ ss,
    (s.white = false ∧ ∀ q ∈ s.gates, q = 0 ∨ q = 2 ∨ q = 4) ∨
    (s.white = false ∧ Intervals B s.gates) ∨
    (s.white = true ∧ Plain s.gates)

theorem Graph.roles (G : Graph g) (name : Vertex → Name M w) (pos : 0 < w) :
    Roles (2*K w) (G.strands name) := by
  intro s h
  simp only [Graph.strands,List.mem_append,List.mem_ofFn,List.mem_replicate] at h
  rcases h with ((⟨_,rfl⟩|⟨_,rfl⟩)|⟨_,rfl⟩)|⟨_,rfl⟩
  · exact .inl ⟨rfl,data_range _ _ _⟩
  · exact .inl ⟨rfl,data_range _ _ _⟩
  · exact .inr (.inl ⟨rfl,supply_intervals _ _ pos⟩)
  · refine .inr (.inr ⟨rfl,?_⟩)
    intro q hq
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hq
    exact gate_width ha

theorem Intervals.even {ds : List ℕ} (h : Intervals B ds) : span ds % 2 = 0 := by
  induction h with
  | last p _ => exact p.triple_even
  | @more l r p _ _ ih =>
    have := p.triple_even
    rw [span_append,show span (2::r) = 16+span r by rfl]
    omega

theorem Intervals.range {ds : List ℕ} (h : Intervals B ds) :
    ∀ q ∈ ds, q = 0 ∨ q = 1 ∨ q = 2 := by
  have aux (l : List ℕ) (h : Plain l) : ∀ q ∈ passes l, q = 0 ∨ q = 1 ∨ q = 2 := by
    intro q u
    simp only [passes,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
      List.mem_reverse] at u
    have := h q
    tauto
  induction h with
  | last p _ => exact aux _ p
  | more p _ _ ih =>
    intro q u
    rcases List.mem_append.mp u with v|v
    · exact aux _ p _ v
    rcases List.mem_cons.mp v with rfl|v
    · omega
    · exact ih _ v

theorem Roles.even (h : Roles B ss) : ∀ s ∈ ss, span s.gates % 2 = 0 := by
  intro s hs
  rcases h _ hs with ⟨_,p⟩|⟨_,p⟩|⟨_,p⟩
  · apply even_span
    intro q hq
    have := p q hq
    omega
  · exact p.even
  · exact p.even

/-- The parity of black terminals (the opposite parity for middles). -/
def black (ss : List Strand) : ℕ := if (ss.headD ⟨false,[]⟩).white then 0 else 1

theorem Roles.origin (h : Roles B ss) {pre post : List Strand} {s : Strand}
    (occ : ss = pre ++ s::post) (col : s.white = false) (g m : ℕ) :
    (offset g m pre s + 1) % 2 = black ss := by
  have pr : ∀ t ∈ pre, span t.gates % 2 = 0 := by
    intro t ht
    exact h.even _ (by rw [occ]; exact List.mem_append_left _ ht)
  have eq : ss.headD ⟨false,[]⟩ = pre.headD s := by
    rw [occ]
    cases pre <;> simp
  have p := offset_parity g m pre s pr
  rw [col] at p
  rw [black,eq]
  cases j : (pre.headD s).white <;> rw [j] at p <;> simp at p ⊢ <;> omega

namespace Spell.Event
variable (e : Event g m ss)

theorem q_mem : e.q ∈ e.s.gates := by rw [e.gates]; simp

theorem range (h : Roles B ss) : e.q = 0 ∨ e.q = 1 ∨ e.q = 2 ∨ e.q = 4 := by
  rcases h _ e.member with ⟨_,p⟩|⟨_,p⟩|⟨_,p⟩
  · have := p _ e.q_mem
    omega
  · have := p.range _ e.q_mem
    omega
  · have := p _ e.q_mem
    omega

theorem origin (h : Roles B ss) (col : e.s.white = false) :
    (offset g m e.pre e.s + 1) % 2 = black ss :=
  h.origin e.strand col g m

theorem four_black (h : Roles B ss) (four : e.q = 4) :
    e.left.val % 2 = black ss ∧ e.right.val % 2 = black ss := by
  rcases h _ e.member with ⟨col,p⟩|⟨_,p⟩|⟨_,p⟩
  · have b := e.origin h col
    have u : span e.l % 2 = 0 := by
      apply even_span
      intro t ht
      have := p t (by rw [e.gates]; exact List.mem_append_left _ ht)
      omega
    rw [e.right_eq]
    have a : e.left.val = offset g m e.pre e.s + span e.l + 3 := rfl
    omega
  · have := p.range _ e.q_mem
    omega
  · have := p _ e.q_mem
    omega

theorem one_interval (h : Roles B ss) (one : e.q = 1) :
    e.s.white = false ∧ ∃ u l v, Around B e.l e.r u l v := by
  rcases h _ e.member with ⟨_,p⟩|⟨col,p⟩|⟨_,p⟩
  · have := p _ e.q_mem
    omega
  · exact ⟨col,p.turn (by rw [e.gates,one])⟩
  · have := p _ e.q_mem
    omega

theorem turn_parity (h : Roles B ss) (one : e.q = 1)
    {u l v : List ℕ} (a : Around B e.l e.r u l v) :
    (e.left.val % 2 = black ss ↔ span e.l = span u + span l) ∧
    (e.right.val % 2 = black ss ↔ span e.l = span u + 2*span l + 11) := by
  have b := e.origin h (e.one_interval h one).1
  have p := a.position
  have d := a.even
  have t := a.plain.even
  have left : e.left.val = offset g m e.pre e.s + span e.l + 3 := rfl
  rw [e.right_eq]
  omega

end Spell.Event

end CubicHP
