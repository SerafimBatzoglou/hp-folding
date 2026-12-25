module

public import CubicHP.Size
public import CubicHP.Slots
public import CubicHP.Stack

/-! An instance uses the lists of graph edges, without a packing. Vertices
    in distinct parts have different constructors even with equal numbers. -/
@[expose] public section
namespace CubicHP

inductive Vertex
  | A (id : ℕ) | B (id : ℕ) | C (id : ℕ)
  deriving DecidableEq, Repr

structure Graph (g : ℕ) where
  ab : Fin g → ℕ × ℕ
  bc : Fin g → ℕ × ℕ
  ac : Fin g → ℕ × ℕ
  ab_inj : Function.Injective ab
  bc_inj : Function.Injective bc
  ac_inj : Function.Injective ac

variable {M w g : ℕ}

theorem gate_width {hit : Fin M → Fin w → Fin 6 → Bool}
    {a : Gate} (h : a ∈ schedule hit) : a.width = 0 ∨ a.width = 2 := by
  obtain ⟨i,_,b⟩ := List.mem_flatMap.mp h
  rcases List.mem_append.mp b with c|c
  · exact (show ∀ e ∈ preamble, e.width = 0 ∨ e.width = 2 by decide) a c
  · obtain ⟨j,_,d⟩ := List.mem_flatMap.mp c
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp d
    exact Or.inr rfl

theorem supply_range (acc : List ℕ) (gs : List Gate)
    (a : ∀ x ∈ acc, x = 0 ∨ x = 2) (b : ∀ x ∈ gs, x.width = 0 ∨ x.width = 2) :
    ∀ q ∈ supplyAux acc gs, q = 0 ∨ q = 1 ∨ q = 2 := by
  have pass (l : List ℕ) (h : ∀ x ∈ l, x = 0 ∨ x = 2) :
      ∀ q ∈ passes l.reverse, q = 0 ∨ q = 1 ∨ q = 2 := by
    intro q hq
    simp only [passes,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
      List.mem_reverse] at hq
    have := h q
    tauto
  induction gs generalizing acc with
  | nil => exact pass _ a
  | cons e es ih =>
    have tail : ∀ x ∈ es, x.width = 0 ∨ x.width = 2 :=
      fun x hx => b x (List.mem_cons_of_mem _ hx)
    rw [supplyAux]
    split
    · intro q hq
      rcases List.mem_append.mp hq with h|h
      · exact pass _ a _ h
      · rcases List.mem_cons.mp h with h|h
        · exact Or.inr (Or.inr h)
        · exact ih [] (by simp) tail _ h
    · apply ih _ _ tail
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact b _ (by simp)
      · exact a x hx

theorem data_range (s : Side) (x y : Name M w) :
    ∀ q ∈ (data s x y).gates, q = 0 ∨ q = 2 ∨ q = 4 := by
  intro q h
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
  have := gate_width ha
  split <;> omega

theorem data_rated (s : Side) (x y : Name M w) : Spell.Rated (K w*M) (data s x y) := by
  refine ⟨(data_length ..).ge,by rw [data_length]; omega,?_⟩
  intro q h
  have := data_range s x y q h
  omega

theorem supply_rated (x y : Name M w) : Spell.Rated (K w*M) (supply x y) := by
  have len := supply_length x y
  refine ⟨by omega,by omega,?_⟩
  intro q h
  have := supply_range [] (schedule fun i j k => supplyHit (x i j) (y i j) k)
    (by simp) (fun _ h => gate_width h) q h
  omega

theorem idle_rated (M w : ℕ) : Spell.Rated (K w*M) (idle M w) := by
  refine ⟨(idle_length ..).ge,by rw [idle_length]; omega,?_⟩
  intro q h
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
  have := gate_width ha
  omega

namespace Graph
open Vertex

variable (G : Graph g) (name : Vertex → Name M w)

def strands : List Strand :=
  List.ofFn (fun e => data .AB (name (A (G.ab e).1)) (name (B (G.ab e).2))) ++
  List.ofFn (fun e => data .BC (name (B (G.bc e).1)) (name (C (G.bc e).2))) ++
  List.ofFn (fun e => supply (name (A (G.ac e).1)) (name (C (G.ac e).2))) ++
  List.replicate (3*g) (idle M w)

def word := Spell.word g (K w*M) (G.strands name)

theorem strands_length : (G.strands name).length = 6*g := by simp [strands]; omega

theorem strands_rated : ∀ s ∈ G.strands name, Spell.Rated (K w*M) s := by
  intro s h
  simp only [strands,List.mem_append,List.mem_ofFn,List.mem_replicate] at h
  rcases h with ((⟨_,rfl⟩|⟨_,rfl⟩)|⟨_,rfl⟩)|⟨_,rfl⟩
  · exact data_rated ..
  · exact data_rated ..
  · exact supply_rated ..
  · exact idle_rated ..

theorem syntax_word : Syntax (G.word name) := Spell.syntax_word ..

theorem length_bound : (G.word name).length ≤ 1 + 6*g*Spell.perStrand g (K w*M) := by
  have h := Spell.length_bound g _ _ (G.strands_rated name)
  rw [strands_length] at h
  exact h

theorem h_bounds (pos : 0 < M) :
    g * (K w*M) ≤ (hs (G.word name)).card ∧
    (hs (G.word name)).card ≤ 1000*g*(K w*M) := by
  have h := Spell.count_bounds g _ _ (G.strands_rated name)
  rw [strands_length] at h
  have hp : 1 ≤ K w*M := Nat.mul_pos (show 0 < K w by unfold K; omega) pos
  have a := Nat.mul_le_mul_left g (show K w*M ≤ 6*(3*(K w*M+1)) by omega)
  have b := Nat.mul_le_mul_left g (show 6*(33*(K w*M+1)) ≤ 1000*(K w*M) by omega)
  rw [← Nat.mul_assoc g 6, Nat.mul_comm g 6] at a
  rw [← Nat.mul_assoc g 6, Nat.mul_comm g 6, ← Nat.mul_assoc g 1000, Nat.mul_comm g 1000] at b
  exact ⟨a.trans h.1,h.2.trans b⟩

theorem exceptional_bound : (exceptional (G.word name)).card ≤ 12*g := by
  have h := Spell.exceptions_bound g (K w*M) (G.strands name)
  rw [strands_length] at h
  exact h.trans (by omega)

theorem zone (f : Fold (G.word name)) (r : ℕ) :
    (f.seedZone r).card ≤ (f.deficit+12*g)*(2*r+1)^3 :=
  (f.seedZone_bound (G.syntax_word name).capped _).trans
    (Nat.mul_le_mul_right _ (Nat.add_le_add_left (G.exceptional_bound name) _))

end Graph
end CubicHP
