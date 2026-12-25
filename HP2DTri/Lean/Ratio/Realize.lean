module
public import Ratio.Frames

/-! Realizing arbitrary graph paths on the original input, including
both tails. The rendering functions take actual lengths, never flags. -/
@[expose] public section
namespace Ratio
open Letter

structure Plan where
  first : Site
  moves : List Move
  last : Site

def extendSites (last p : Site) : List Move → List ℕ → ℕ → List Site
  | m::ms, n::ns, r => m.render p n ++ extendSites last (p+m.q) ms ns r
  | _, _, r => tailSites p last r

def Plan.render (b : Plan) (l : ℕ) (ns : List ℕ) (r : ℕ) : List Site :=
  initial b.first l ++ extendSites b.last 0 b.moves ns r

namespace Frame

inductive Sequence : Frame → Flags → List Move → Site → ℕ → Prop
  | done {F d} : Stop F d → Sequence F [] [] d 0
  | more {F T k m v ks ms d s} :
      F.Step T k m v → Sequence T ks ms d s → Sequence F (k::ks) (m::ms) d (v+s)

variable {d : Site} {F : Frame} {s : ℕ} {ms : List Move} {ns : List ℕ}

theorem Sequence.finish (h : Sequence F (ns.map flag) ms d s)
    {p : Site} {w : Word} {xs : List Site} (a : F.Present p w xs) (r : ℕ) :
    let out := xs ++ extendSites d p ms ns r
    Walk (w ++ after ns r) out ∧
      (inside (paint w xs)).card + 2 * (s + zeros (ns.map flag)) ≤
        (inside (paint (w ++ after ns r) out)).card := by
  induction ns generalizing ms F s w xs p with
  | nil =>
    cases h with
    | done stop =>
      refine ⟨stop.finish a r,?_⟩
      simp [extendSites,after,paint_append a.walk.size,polar_empty,zeros]
  | cons n ns ih =>
    cases h with
    | @more _ T _ m v _ rest _ t e suffix =>
      obtain ⟨b,pay⟩ := e.advance a
      obtain ⟨walk,credits⟩ := ih suffix b
      dsimp only [extendSites] at *
      rw [after_split,← List.append_assoc,← List.append_assoc]
      refine ⟨walk,?_⟩
      rw [List.map_cons,zeros_cons]
      omega

end Frame

def Plan.Valid (b : Plan) (w : Flags) (s : ℕ) :=
  ∃ F : Frame, F.Start b.first ∧ F.Sequence w b.moves b.last s

theorem Plan.realize {b : Plan} {ns : List ℕ} {s : ℕ}
    (h : b.Valid (ns.map flag) s) (l r : ℕ) :
    ∃ walk : Walk (spell l ns r) (b.render l ns r), s ≤ walk.fold.score := by
  obtain ⟨F,start,seq⟩ := h
  obtain ⟨result,cost⟩ := seq.finish (start.present l) r
  rw [← spell_split] at result cost
  refine ⟨result,?_⟩
  have e := result.score
  rw [bonds_spell] at e
  unfold render at *
  omega

namespace Graph
variable {ι : Type} (G : Graph ι)

/-- Only the transitions actually offered to the optimizer need checking. -/
structure Physical where
  frame : ι → Frame
  first : Site
  last : ι → Site
  start : (frame G.start).Start first
  stop : ∀ i, G.last i → (frame i).Stop (last i)
  step : ∀ i k j v, G.edge i k j v → ∃ m, (frame i).Step (frame j) k m v

variable {G} (M : G.Physical)

theorem Physical.follow {w : Flags} {i j : ι} {s : ℕ}
    (path : G.Path i w j s) (done : G.last j) :
    ∃ ms, (M.frame i).Sequence w ms (M.last j) s := by
  induction path with
  | nil => exact ⟨[],.done (M.stop _ done)⟩
  | cons e _ ih =>
    obtain ⟨m,step⟩ := M.step _ _ _ _ e
    obtain ⟨ms,seq⟩ := ih done
    exact ⟨m::ms,.more step seq⟩

include M in
theorem Physical.plan {w : Flags} {s : ℕ} (h : G.Accept G.start w s) :
    ∃ b : Plan, b.Valid w s := by
  obtain ⟨j,path,done⟩ := h
  obtain ⟨ms,seq⟩ := M.follow path done
  exact ⟨⟨M.first,ms,M.last j⟩,M.frame G.start,M.start,seq⟩

include M in
theorem Physical.realize {ns : List ℕ} {s : ℕ}
    (h : G.Accept G.start (ns.map flag) s) (l r : ℕ) :
    ∃ f : Fold (spell l ns r), s ≤ f.score := by
  obtain ⟨b,v⟩ := M.plan h
  obtain ⟨w,e⟩ := Plan.realize v l r
  exact ⟨w.fold,e⟩

end Graph
end Ratio
