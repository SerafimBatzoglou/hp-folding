module

public import CubicHP.Early

/-! Follow the first two joins from the closer triple, retaining the
    original dimer index rather than just an unlabeled geometric path. -/
@[expose] public section
namespace CubicHP
namespace Fold

variable {w : Word} {f : Fold w} {i j k : Idx w} {q : ℕ} {n x : Site}

theorem Width.second_double (p : f.Width x n 2) : f.Two (inner x n) (-n) := by
  cases p.ray with
  | double _ tail =>
    cases tail with
    | double h _ =>
      rw [deeper,neg_neg] at h
      exact h

theorem first_position (s : Syntax w) (r : Reading i q j)
    (a : f.Face (f.pos i) n) (c : f.Ready 4 (f.pos i))
    (ex : (j.val = i.val+(4+5*q) ∧ k.val = i.val+4) ∨
          (i.val = j.val+(4+5*q) ∧ i.val = k.val+4)) :
    f.pos k = hop (f.pos i) n ∧ f.Face (f.pos k) (-n) := by
  cases r with
  | arrive b _ _ =>
    have e : k = j := Fin.ext (by omega)
    rw [e]
    exact gap_hop s b a c
  | @dimer _ _ _ _ u _ _ _ b step _ rest =>
    have e := b.indices
    have d := rest.bounds
    unfold Along at step
    have z : k = u := Fin.ext (by omega)
    rw [z]
    exact gap_hop s b a c

theorem second_position (s : Syntax w) (r : Reading i 4 j)
    (a : f.Face (f.pos i) n) (c : f.Ready 10 (f.pos i))
    (p : f.Paired (hop (f.pos i) n) (hop (f.pos i) n+n))
    (w2 : f.Width (f.pos i) n 2)
    (ex : (j.val = i.val+24 ∧ k.val = i.val+9) ∨
          (i.val = j.val+24 ∧ i.val = k.val+9)) :
    f.pos k = inner (f.pos i) n ∧ f.Face (f.pos k) (-n) := by
  cases r with
  | @dimer _ _ _ _ u v _ _ b step term rest =>
    obtain ⟨eq,_⟩ := gap_hop s b a c.weaken
    have e := b.indices
    have d := rest.bounds
    have rel := step
    unfold Along at rel
    have bnd : f.Paired (hop (f.pos i) n) (f.pos v) :=
      ⟨u,v,b.ends.2,term,step,eq,rfl⟩
    have ev := bnd.unique p
    have face := w2.first_double.2
    rw [neg_neg,← ev] at face
    have cl : f.Ready 4 (f.pos v) := c.index (by omega) (by omega)
    have hit := first_position (k := k) s rest face cl (by omega)
    rw [ev] at hit
    exact hit

theorem early_position (s : Syntax w) (r : Reading i q j)
    (a : f.Three (f.pos i) n) (c : f.Ready 10 (f.pos i))
    (p : f.Forced (f.pos i) n (f.pos j) q) (e : Early i j q k) :
    f.Face (f.pos k) (-n) ∧
      (f.pos k = hop (f.pos i) n ∨ (q = 4 ∧ f.pos k = inner (f.pos i) n)) := by
  unfold Early at e
  by_cases h : (j.val = i.val+(4+5*q) ∧ k.val = i.val+4) ∨
      (i.val = j.val+(4+5*q) ∧ i.val = k.val+4)
  · obtain ⟨u,v⟩ := first_position s r a.1 c.weaken h
    exact ⟨v,.inl u⟩
  · obtain rfl : q = 4 := by omega
    obtain ⟨w2,_,_,_,_,_,_,b,_⟩ := p.2.2.2 rfl
    obtain ⟨u,v⟩ := second_position (k := k) s r a.1 c b.enter w2 (by omega)
    exact ⟨v,.inr ⟨rfl,u⟩⟩

/-- The opposite side of the central three-P gap is another
    dimer layer. The selected dimer therefore cannot be first. -/
theorem inner_position (s : Syntax w) (r : Reading i q j)
    (a : f.Three (f.pos i) n) (c : f.Ready 10 (f.pos i))
    (p : f.Forced (f.pos i) n (f.pos j) q) (e : Early i j q k)
    {v : Site} (face : f.Face (f.pos k) v) (opp : f.Two (hop (f.pos k) v) (-v)) :
    v = -n ∧ q = 4 ∧ f.pos k = inner (f.pos i) n := by
  obtain ⟨u,h⟩ := early_position s r a c p e
  obtain ⟨l,d⟩ := e.near
  have cl : f.Ready 0 (f.pos k) := c.index (by omega) (by omega)
  have eq := face.unique u s (cl.clean.here face.occ)
  refine ⟨eq,h.resolve_left ?_⟩
  intro hit
  rw [eq,hit,hop_back,neg_neg] at opp
  exact opp.not_three a

end Fold
end CubicHP
