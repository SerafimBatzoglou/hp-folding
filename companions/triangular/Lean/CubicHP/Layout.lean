module

public import CubicHP.Decode

/-! Relate the unexpanded schedule to the three-pass supply list.
    Both the hit positions and the length bound are retained. -/
@[expose] public section
namespace CubicHP

def inactive (l : List ℕ) := l.map fun k => Gate.mk k false
def trigger := Gate.mk 2 true

inductive Layout (B : ℕ) : List Gate → List ℕ → Prop
  | last {l : List ℕ} (straight : Plain l) (short : l.length < B) :
      Layout B (inactive l) (passes l)
  | more {l ds : List ℕ} {gs : List Gate} (straight : Plain l) (short : l.length < B)
      (tail : Layout B gs ds) :
      Layout B (inactive l ++ trigger::gs) (passes l ++ 2::ds)

variable {B M w : ℕ} {l t u v ds : List ℕ} {gs : List Gate}

theorem first_one (p : Plain l) (q : Plain t) (h : l ++ 1::u = t ++ 1::v) :
    l = t ∧ u = v := by
  obtain ⟨x,rfl,e⟩ := skip_plain q h
  cases x with
  | nil => exact ⟨by simp,(List.cons.inj e).2.symm⟩
  | cons k x =>
    obtain ⟨rfl,_⟩ := List.cons.inj e
    exact (p.no_one (by simp)).elim

theorem passes_inj (p : Plain l) (q : Plain t) (h : passes l ++ u = passes t ++ v) :
    l = t ∧ u = v := by
  have h' := h
  simp only [passes,List.append_assoc,List.singleton_append] at h'
  obtain ⟨rfl,_⟩ := first_one p q h'
  exact ⟨rfl,List.append_cancel_left h⟩

theorem Intervals.uncons (p : Plain l) (h : Intervals B (passes l ++ u)) :
    l.length < B ∧ (u = [] ∨ ∃ ds, u = 2::ds ∧ Intervals B ds) := by
  generalize eq : passes l ++ u = d at h
  cases h with
  | @last t q size =>
    obtain ⟨rfl,rfl⟩ := passes_inj p q (v := []) (by simpa using eq)
    exact ⟨size,.inl rfl⟩
  | @more t ds q size tail =>
    obtain ⟨rfl,rfl⟩ := passes_inj p q eq
    exact ⟨size,.inr ⟨_,rfl,tail⟩⟩

theorem layout_aux (a : List ℕ) (p : Plain a)
    (clk : Clock gs) (fires : ∀ g ∈ gs, g.hit = true → g.width = 2)
    (h : Intervals B (supplyAux a gs)) :
    Layout B (inactive a.reverse ++ gs) (supplyAux a gs) := by
  induction gs generalizing a with
  | nil =>
    simp only [supplyAux,List.append_nil] at h ⊢
    exact .last p.rev (Intervals.uncons p.rev (u := []) (by simpa using h)).1
  | cons g gs ih =>
    have c : Clock gs := fun x hx => clk _ (List.mem_cons_of_mem _ hx)
    have f := fun x (hx : x ∈ gs) => fires x (List.mem_cons_of_mem _ hx)
    rw [supplyAux] at h ⊢
    by_cases b : g.hit = true
    · rw [ite_eq_left b] at h ⊢
      obtain ⟨len,empty|⟨ds,eq,rest⟩⟩ := Intervals.uncons p.rev h
      · contradiction
      have e : g = trigger := by
        have w := fires g (by simp) b
        cases g
        simp_all [trigger]
      obtain rfl := (List.cons.inj eq).2
      rw [e]
      exact .more p.rev len (ih [] (by simp [Plain]) c f rest)
    · rw [ite_eq_right b] at h ⊢
      have q : Plain (g.width::a) := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl|m
        · exact clk _ (by simp)
        · exact p _ m
      have t := ih _ q c f h
      have eq : Gate.mk g.width false = g := by cases g; simp_all
      simpa only [List.reverse_cons,inactive,List.map_append,List.map_cons,List.map_nil,
        List.append_assoc,List.singleton_append,eq] using t

theorem supply_layout (A C : Name M w) (pos : 0 < w) :
    Layout (2*K w) (supplyPlan A C) (supply A C).gates := by
  apply layout_aux [] (by simp [Plain]) (gs := supplyPlan A C)
    (fun _ h => gate_width h) _ (supply_intervals A C pos)
  intro a ha h
  obtain ⟨i,_,b⟩ := List.mem_flatMap.mp ha
  rcases List.mem_append.mp b with c|c
  · rw [(show ∀ e ∈ preamble, e.hit = false by decide) _ c] at h
    contradiction
  · obtain ⟨j,_,d⟩ := List.mem_flatMap.mp c
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp d
    rfl

end CubicHP
