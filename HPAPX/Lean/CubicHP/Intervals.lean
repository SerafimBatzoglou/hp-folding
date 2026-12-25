module

public import CubicHP.Incident

/-! Bound supply intervals by tracking the unflushed prefix through
    packet boundaries. A hit resets the list, even for consecutive hits. -/
@[expose] public section
namespace CubicHP

def Plain (l : List ℕ) := ∀ q ∈ l, q = 0 ∨ q = 2

variable {l r : List ℕ} {B : ℕ}

theorem Plain.rev (h : Plain l) : Plain l.reverse := by simpa [Plain] using h

theorem Plain.even (h : Plain l) : Spell.span l % 2 = 0 := by
  apply Spell.even_span
  intro q hq
  have := h q hq
  omega

theorem Plain.bound (h : Plain l) : Spell.span l ≤ 16*l.length := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons x l ih =>
    have u := h x (by simp)
    have v := ih fun y hy => h y (List.mem_cons_of_mem x hy)
    rw [List.length_cons]
    change 6+5*x+Spell.span l ≤ _
    omega

theorem Plain.no_one (h : Plain l) : 1 ∉ l := by
  intro m
  have := h _ m
  omega

theorem Plain.triple_even (h : Plain l) : Spell.span (passes l) % 2 = 0 := by
  apply Spell.passes_even
  intro q hq
  have := h q hq
  omega

/-- B bounds the number of triple levels in each single pass. -/
inductive Intervals (B : ℕ) : List ℕ → Prop
  | last {l : List ℕ} (straight : Plain l) (short : l.length < B) : Intervals B (passes l)
  | more {l r : List ℕ} (straight : Plain l) (short : l.length < B) (rest : Intervals B r) :
      Intervals B (passes l ++ 2::r)

def Fires (gs : List Gate) := ∃ a ∈ gs, a.hit = true

def Clock (gs : List Gate) := ∀ a ∈ gs, a.width = 0 ∨ a.width = 2

theorem process_packet {gs tail : List Gate} (widths : Clock gs)
    (finish : ∀ a, Plain a → a.length < B → Intervals (2*B) (supplyAux a tail))
    (acc : List ℕ) (clean : Plain acc) (size : gs.length ≤ B)
    (small : acc.length + gs.length < 2*B)
    (reset : Fires gs ∨ acc.length + gs.length < B) :
    Intervals (2*B) (supplyAux acc (gs++tail)) := by
  induction gs generalizing acc with
  | nil =>
    have no : ¬ Fires [] := by simp [Fires]
    exact finish acc clean (by simpa using reset.resolve_left no)
  | cons g gs ih =>
    have sub : Clock gs := fun x hx => widths x (List.mem_cons_of_mem _ hx)
    rw [List.length_cons] at size small reset
    rw [List.cons_append,supplyAux]
    split
    next h =>
      apply Intervals.more clean.rev (by rw [List.length_reverse]; omega)
      exact ih sub [] (by simp [Plain]) (by omega) (by simp; omega) (.inr (by simp; omega))
    next h =>
      have a : Plain (g.width::acc) := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl|m
        · exact widths _ (by simp)
        · exact clean x m
      apply ih sub _ a (by omega) (by rw [List.length_cons]; omega)
      rcases reset with ⟨x,hx,b⟩|e
      · rcases List.mem_cons.mp hx with rfl|t
        · exact (h b).elim
        · exact .inl ⟨x,t,b⟩
      · exact .inr (by rw [List.length_cons]; omega)

variable {M w : ℕ}

theorem packet_fires (hit : Fin w → Fin 6 → Bool) (j : Fin w) (k : Fin 6)
    (h : hit j k = true) : Fires (packet hit) :=
  ⟨⟨2,hit j k⟩,List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨j,List.mem_finRange _,List.mem_ofFn.mpr ⟨k,rfl⟩⟩),h⟩

theorem supply_fires (x z : Name M w) (pos : 0 < w) (i : Fin M) :
    Fires (packet fun j k => supplyHit (x i j) (z i j) k) :=
  packet_fires _ ⟨0,pos⟩ 2 (by simp [supplyHit])

theorem data_fires (s : Side) (x y : Name M w) (pos : 0 < w) (i : Fin M) :
    Fires (packet fun j k => dataHit ⟨s,x i j,y i j⟩ k) := by
  let j : Fin w := ⟨0,pos⟩
  cases s with
  | AB =>
    apply packet_fires _ j ⟨(x i j).toNat,by cases x i j <;> decide⟩
    simp [dataHit]
  | BC =>
    apply packet_fires _ j ⟨4+(y i j).toNat,by cases y i j <;> decide⟩
    simp [dataHit]

theorem supply_intervals (x z : Name M w) (pos : 0 < w) :
    Intervals (2*K w) (supply x z).gates := by
  let hit := fun i j k => supplyHit (x i j) (z i j) k
  have kp : 0 < K w := by unfold K; omega
  have packets (is : List (Fin M)) : ∀ a, Plain a → a.length < K w →
      Intervals (2*K w) (supplyAux a (is.flatMap fun i => packet (hit i))) := by
    induction is with
    | nil =>
      intro a ha len
      exact .last ha.rev (by rw [List.length_reverse]; omega)
    | cons i is ih =>
      intro a ha len
      have clk : Clock (packet (hit i)) := by
        intro e he
        exact gate_width (hit := hit) (List.mem_flatMap.mpr ⟨i,List.mem_finRange _,he⟩)
      rw [List.flatMap_cons]
      exact process_packet clk ih a ha (packet_length _).le (by rw [packet_length]; omega)
        (.inl (supply_fires x z pos i))
  exact packets _ [] (by simp [Plain]) kp

end CubicHP
