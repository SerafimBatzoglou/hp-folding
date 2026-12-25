module

public import CubicHP.Lane

/-! Section 4. Exact local cubic gate behavior for every graph word.
    The two false alternatives no longer occur. Every dimer is exposed
    as an actual covalent bond of the original binary walk. -/
@[expose] public section
namespace CubicHP
namespace Fold

variable {w : Word} {f : Fold w} {i j : Idx w} {q : ℕ} {n x z : Site}

def Forced (f : Fold w) (x n z : Site) (q : ℕ) :=
  (q = 0 → f.Direct x n z 0) ∧
  (q = 1 → f.Width x n 2 ∧ f.Three z n ∧
    ∃ t, Across n t ∧ z = x+t ∧ f.Paired (hop x n) (hop x n+t)) ∧
  (q = 2 → f.Direct x n z 2 ∧ f.Paired (hop x n) (hop x n+n) ∧
    f.Paired (inner x n) (inner x n+n)) ∧
  (q = 4 → f.Width x n 2 ∧ f.Three z (-n) ∧
    ∃ t v, Across n t ∧ Across n v ∧ t+v ≠ 0 ∧
      f.Switch x n t v ∧ z = acrossGate x n 2 + t + v)

theorem forced (s : Syntax w) (p : Reading i q j) (a : f.Three (f.pos i) n)
    (c : f.Ready 50 (f.pos i)) (w02 : f.Width (f.pos i) n 0 ∨ f.Width (f.pos i) n 2) :
    f.Forced (f.pos i) n (f.pos j) q := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro rfl
    obtain ⟨w,e⟩ := width_zero s p a c.weaken
    exact ⟨w,e,by rw [e]; exact w.next_triple⟩
  · rintro rfl
    rcases width_one s p a c.weaken with m|⟨w1,_⟩
    · have w2 := w02.resolve_left fun h => m.first_two.not_three h.next_triple
      have b := m.end_face
      rw [neg_neg] at b
      exact ⟨w2,b,m.side_bond a.1.unit⟩
    · rcases w02 with z|z <;> have := z.unique w1 <;> omega
  · rintro rfl
    obtain ⟨w2,m⟩ := width_two s p a c.weaken
    obtain ⟨first,last⟩ := m.enter s c.clean.weaken a
    exact ⟨⟨w2,w2.direct m s c.clean.weaken,m.end_face⟩,first,last.last_bond a.1.unit⟩
  · rintro rfl
    obtain ⟨wt,m⟩ := width_four s p a c
    have w2 := wt.resolve_right fun w4 => by
      rcases w02 with z|z <;> have := z.unique w4 <;> omega
    obtain ⟨t,v,ht,hv,ne,_,_,b,e⟩ := m.detour_bonds s c.clean.weaken w2
    exact ⟨w2,m.end_face,t,v,ht,hv,ne,b,e⟩

end Fold

namespace Spell
variable {g m B : ℕ} {ss : List Strand} {f : Fold (word g m ss)}

/-- The first clause also covers physical faces whose word role
    and orientation are initially unknown. -/
def ExactGates (g m : ℕ) (ss : List Strand) (f : Fold (word g m ss)) (Z : Finset Site) :=
  (∀ x n, x ∉ Z → f.Three x n → f.Width x n 0 ∨ f.Width x n 2) ∧
  ∀ e : Event g m ss, (e.q = 0 ∨ e.q = 1 ∨ e.q = 2 ∨ e.q = 4) ∧
    (f.pos e.left ∉ Z → ∃ n, f.Three (f.pos e.left) n ∧
      f.Forced (f.pos e.left) n (f.pos e.right) e.q) ∧
    (f.pos e.right ∉ Z → ∃ n, f.Three (f.pos e.right) n ∧
      f.Forced (f.pos e.right) n (f.pos e.left) e.q)

theorem exact_gates (h : Roles B ss) (f : Fold (word g m ss)) :
    ExactGates g m ss f (f.seedZone (50*B+101)) := by
  have s := syntax_word g m ss
  refine ⟨fun _ _ a t => widths h t (Fold.ready_away s.capped a),?_⟩
  intro e
  have go (i j : Idx (word g m ss)) (t : Tip i) (p : Reading i e.q j)
      (u : f.pos i ∉ f.seedZone (50*B+101)) :
      ∃ n, f.Three (f.pos i) n ∧ f.Forced (f.pos i) n (f.pos j) e.q := by
    have c := Fold.ready_away s.capped u
    obtain ⟨n,a⟩ := Fold.Tip_three s t c.clean.weaken
    exact ⟨n,a,Fold.forced s p a c.weaken (widths h a c)⟩
  exact ⟨e.range h,go _ _ e.read.1 e.read.2.2.1,go _ _ e.read.2.1 e.read.2.2.2⟩

end Spell

theorem Graph.exact_gates {g M w : ℕ} (G : Graph g) (name : Vertex → Name M w) (pos : 0 < w)
    (f : Fold (G.word name)) :
    f.deficit + 2*f.score = 4*(hs (G.word name)).card ∧
    ∃ Z : Finset Site, Z.card ≤ (f.deficit+12*g)*(200*K w+203)^3 ∧
      Spell.ExactGates g (K w*M) (G.strands name) f Z := by
  refine ⟨f.degree_budget (G.syntax_word name).capped,_,?_,Spell.exact_gates (G.roles name pos) f⟩
  have z := G.zone name f (50*(2*K w)+101)
  rwa [show 2*(50*(2*K w)+101)+1 = 200*K w+203 by omega] at z

end CubicHP
