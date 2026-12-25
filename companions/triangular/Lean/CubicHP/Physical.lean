module

public import CubicHP.Detour
public import CubicHP.Locate
public import CubicHP.Instance

/-! Physical alternatives for every encoded gate in an arbitrary fold.
    The defect budget covers every departing H site excluded from the
    classification, regardless of the number of P letters in the word. -/
@[expose] public section
namespace CubicHP
namespace Fold
variable {w : Word} {f : Fold w} {i j : Idx w} {n x z : Site}

theorem Tip_three (s : Syntax w) (tip : Tip i) (cl : f.Clean 4 (f.pos i)) :
    ∃ n, f.Three (f.pos i) n := by
  obtain ⟨j,a,m⟩ := tip
  have t := s.next_terminal m (along_symm a)
  obtain ⟨u,h⟩ := terminal_face f t
  rcases h.slab s cl with d|q
  · obtain ⟨_,k,ik,b⟩ := d.dimer s cl.weaken
    exact (b.not_middle (t.unique_H a ik m.1 b.1 ▸ m)).elim
  · exact ⟨u,q⟩

/-- Direct passage across exactly k dimer layers. -/
def Direct (f : Fold w) (x n z : Site) (k : ℕ) :=
  f.Width x n k ∧ z = acrossGate x n k ∧ f.Three z (-n)

/-- Physical outcomes with all displacements measured on the actual walk. -/
def Alternatives (f : Fold w) (x n z : Site) (q : ℕ) :=
  (q = 0 → f.Direct x n z 0) ∧
  (q = 1 → f.Direct x n z 1 ∨
    (f.Three z n ∧ ∃ t, Across n t ∧ z = x+t)) ∧
  (q = 2 → f.Direct x n z 2) ∧
  (q = 4 → f.Direct x n z 4 ∨
    (f.Width x n 2 ∧ f.Three z (-n) ∧
      ∃ t v, Across n t ∧ Across n v ∧ t+v ≠ 0 ∧
        f.Motion (hop (hop x n+n) n+t) (-n) 2 z n ∧
        f.Motion (hop x n+n+t+v) n 1 z n ∧
        z = acrossGate x n 2 + t + v))

theorem alternatives {q : ℕ} (s : Syntax w) (tip : Tip i) (h : Reading i q j)
    (c : f.Ready 50 (f.pos i)) :
    ∃ n, f.Three (f.pos i) n ∧ f.Alternatives (f.pos i) n (f.pos j) q := by
  obtain ⟨n,start⟩ := Tip_three s tip c.clean.weaken
  refine ⟨n,start,?_,?_,?_,?_⟩
  · rintro rfl
    obtain ⟨w,e⟩ := width_zero s h start c.weaken
    exact ⟨w,e,by rw [e]; exact w.next_triple⟩
  · rintro rfl
    rcases width_one s h start c.weaken with m|⟨a,m⟩
    · have b := m.end_face
      rw [neg_neg] at b
      exact .inr ⟨b,m.reflect_one start.1.unit⟩
    · exact .inl ⟨a,a.direct m s c.clean.weaken,m.end_face⟩
  · rintro rfl
    exact two_straight s h start c.weaken
  · rintro rfl
    obtain ⟨w,m⟩ := width_four s h start c
    rcases w with a|a
    · exact .inr ⟨a,m.end_face,m.detour s c.clean.weaken a⟩
    · exact .inl ⟨a,a.direct m s c.clean.weaken,m.end_face⟩

def Classifies (f : Fold w) (Z : Finset Site) (i j : Idx w) (q : ℕ) :=
  f.pos i ∉ Z → ∃ n, f.Three (f.pos i) n ∧ f.Alternatives (f.pos i) n (f.pos j) q

end Fold

namespace Spell

/-- Test a strand and gate by splitting either list at the intended
    occurrence. Equal spellings at different positions are not conflated. -/
def GateLaw (g m : ℕ) (ss : List Strand) (f : Fold (word g m ss)) (Z : Finset Site) :=
  ∀ (pre : List Strand) (s : Strand) (post : List Strand)
    (before : List ℕ) (q : ℕ) (after : List ℕ),
    ss = pre ++ s::post → s.gates = before ++ q::after →
    ∃ i j : Idx (word g m ss),
      i.val = offset g m pre s + span before + 3 ∧ j.val = i.val + (4+5*q) ∧
      Reading i q j ∧ Reading j q i ∧ f.Classifies Z i j q ∧ f.Classifies Z j i q

theorem gates (g m : ℕ) (ss : List Strand) (f : Fold (word g m ss)) :
    GateLaw g m ss f (f.seedZone 50) := by
  intro pre s post before q after eq e
  subst ss
  have a := located g m pre s post
  rw [e] at a
  obtain ⟨i,j,ei,ej,ti,tj,p,r⟩ := (At.skip before a).read
  have sy := syntax_word g m (pre ++ s::post)
  exact ⟨i,j,ei,by omega,p,r,fun h => Fold.alternatives sy ti p (Fold.ready_away sy.capped h),
    fun h => Fold.alternatives sy tj r (Fold.ready_away sy.capped h)⟩

end Spell

theorem Graph.physical {g M w : ℕ} (G : Graph g) (name : Vertex → Name M w)
    (f : Fold (G.word name)) :
    f.deficit + 2*f.score = 4*(hs (G.word name)).card ∧
    ∃ Z : Finset Site, Z.card ≤ (f.deficit+12*g)*101^3 ∧
      Spell.GateLaw g (K w*M) (G.strands name) f Z :=
  ⟨f.degree_budget (G.syntax_word name).capped,_,G.zone name f 50,Spell.gates g (K w*M) (G.strands name) f⟩

end CubicHP
