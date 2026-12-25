module

public import CubicHP.Physical

/-! The binary coloring is determined by word indices up to one
    global flip. No parity label is attached to the lattice input. -/
@[expose] public section
namespace CubicHP

def level (x : Site) := x.1 + x.2.1 + x.2.2

theorem level_adj {x y : Site} (a : Adj x y) :
    level y = level x + 1 ∨ level y = level x - 1 := by
  have unit : ∀ v ∈ dirs, level v = 1 ∨ level v = -1 := by decide
  have h := unit _ a
  simp only [level,Prod.fst_sub,Prod.snd_sub] at h ⊢
  omega

def Fold.phase {w : Word} (f : Fold w) (i : Idx w) :=
  (level (f.pos i) - (i.val : ℤ)) % 2

theorem Fold.phase_change {w : Word} (f : Fold w) {i j : Idx w}
    (eq : i.val+1 = j.val) : f.phase i = f.phase j := by
  have := level_adj (f.step i j eq)
  unfold phase
  omega

theorem Fold.phase_zero {w : Word} (f : Fold w) (i : Idx w) (z : Idx w)
    (hz : z.val = 0) : f.phase i = f.phase z := by
  induction e : i.val generalizing i with
  | zero => rw [Fin.ext (e.trans hz.symm)]
  | succ n ih =>
    let j : Idx w := ⟨n,by omega⟩
    have step : j.val + 1 = i.val := e.symm
    exact (f.phase_change step).symm.trans (ih j rfl)

theorem Fold.phase_eq {w : Word} (f : Fold w) (i j : Idx w) : f.phase i = f.phase j := by
  let z : Idx w := ⟨0,Nat.zero_lt_of_lt i.isLt⟩
  exact (f.phase_zero i z rfl).trans (f.phase_zero j z rfl).symm

theorem Fold.parity {w : Word} (f : Fold w) (i j : Idx w) :
    level (f.pos i) % 2 = level (f.pos j) % 2 ↔ i.val % 2 = j.val % 2 := by
  have e := f.phase_eq i j
  unfold phase at e
  omega

theorem Fold.adj_parity {w : Word} (f : Fold w) {i j : Idx w}
    (a : Adj (f.pos i) (f.pos j)) : i.val % 2 ≠ j.val % 2 := by
  intro e
  have := (f.parity i j).mpr e
  have := level_adj a
  omega

namespace Spell

theorem span_append (l r : List ℕ) : span (l++r) = span l + span r := by
  simp only [span, List.map_append, List.sum_append]

theorem span_rev (l : List ℕ) : span l.reverse = span l := by
  simp only [span,List.map_reverse,List.sum_reverse]

theorem even_span (l : List ℕ) (h : ∀ q ∈ l, q % 2 = 0) : span l % 2 = 0 := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    have a := h q (by simp)
    have b := ih fun k u => h k (List.mem_cons_of_mem _ u)
    have e : span (q::l) = 6+5*q+span l := rfl
    omega

theorem passes_even (l : List ℕ) (h : ∀ q ∈ l, q % 2 = 0) : span (passes l) % 2 = 0 := by
  have := even_span l h
  unfold passes
  simp only [span_append,span_rev, show span [1] = 11 by rfl]
  omega

theorem aux_even (acc : List ℕ) (gs : List Gate)
    (a : ∀ q ∈ acc, q % 2 = 0) (b : ∀ g ∈ gs, g.width % 2 = 0) :
    span (supplyAux acc gs) % 2 = 0 := by
  induction gs generalizing acc with
  | nil => exact passes_even acc.reverse (by simpa)
  | cons g gs ih =>
    have t : ∀ x ∈ gs, x.width % 2 = 0 := fun x m => b x (List.mem_cons_of_mem _ m)
    rw [supplyAux]
    split
    · have u := ih [] (by simp) t
      have v := passes_even acc.reverse (by simpa)
      rw [span_append,show span (2::supplyAux [] gs) = 16 + span (supplyAux [] gs) by rfl]
      omega
    · exact ih _ (by simpa using And.intro (b g (by simp)) a) t



variable {M w g : ℕ}
theorem schedule_even {hit : Fin M → Fin w → Fin 6 → Bool} :
    ∀ t ∈ schedule hit, t.width % 2 = 0 := by
  intro t ht
  have := gate_width ht
  omega

theorem data_even (s : Side) (x y : Name M w) :
    ∀ q ∈ (data s x y).gates, q % 2 = 0 := by
  intro q h
  have := data_range s x y q h
  omega

theorem strand_even (G : Graph g) (name : Vertex → Name M w) :
    ∀ s ∈ G.strands name, span s.gates % 2 = 0 := by
  intro s h
  simp only [Graph.strands,List.mem_append,List.mem_ofFn,List.mem_replicate] at h
  rcases h with ((⟨_,rfl⟩|⟨_,rfl⟩)|⟨_,rfl⟩)|⟨_,rfl⟩
  · exact even_span _ (data_even _ _ _)
  · exact even_span _ (data_even _ _ _)
  · exact aux_even [] _ (by simp) schedule_even
  · apply even_span
    intro q hq
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hq
    exact schedule_even t ht

theorem offset_parity (g m : ℕ) (pre : List Strand) (s : Strand)
    (h : ∀ t ∈ pre, span t.gates % 2 = 0) :
    offset g m pre s % 2 = if (pre.headD s).white = s.white then 0 else 1 := by
  induction pre with
  | nil => simp [offset]
  | cons t ts ih =>
    have tail := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    have head := h t (by simp)
    have step := steps_parity g m t (ts.headD s)
    rw [offset,List.headD_cons]
    rw [Nat.add_mod,tail,Nat.add_mod _ (steps _ _ _ _),step,Nat.add_mod (span t.gates),head]
    cases t.white <;> cases (ts.headD s).white <;> cases s.white <;> decide

end Spell
end CubicHP
