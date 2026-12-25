module

public import CubicHP.Wiring

/-! Compose all core traces and connector traces in chain order. -/
@[expose] public section
namespace CubicHP.Build
open Letter Spell
variable {g m : ℕ} {J : Route} {t : Placed} {ts : List Placed} {S : Set Rail}

theorem Parked.fresh (h : Parked g m S (t::ts)) {u : Placed} (hu : u ∈ ts) : t ≠ u :=
  fun e => (List.nodup_cons.mp h.starts).1
    (List.mem_map.mpr ⟨u,hu,congrArg Placed.left e.symm⟩)

theorem wire_single (h : Parked g m S (t::ts)) (r : Routing g m (t::ts) J) :
    Single (wire J t ts) := by
  induction ts generalizing t with
  | nil => exact h.first_single
  | cons u us ih =>
    have ht : t ∈ t::u::us := List.mem_cons_self
    have hu : u ∈ t::u::us := List.mem_cons_of_mem _ List.mem_cons_self
    have first := h.first_single.join (r.single t ht u hu)
      (fun a ha b hb => Ne.symm (r.away t ht u hu t ht b hb a ha))
    rw [wire]
    refine first.join (ih h.tail r.tail) ?_
    intro a ha b hb
    rcases List.mem_append.mp ha with x|x <;>
      rcases in_wire hb with ⟨v,hv,y⟩|⟨v,hv,w,hw,y⟩
    · exact h.apart hv x y
    · exact Ne.symm (r.away _ (List.mem_cons_of_mem _ hv) _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)) _ ht b y a x)
    · exact r.away t ht u hu _ (List.mem_cons_of_mem _ hv) a x b y
    · exact r.apart t ht u hu _ (List.mem_cons_of_mem _ hv) _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
        (h.fresh hv) (h.tail.fresh hw) a x b y

theorem emit_pad (g m : ℕ) (t u : Placed) (us : List Placed) :
    emit g m t.source (u.source::us.map Placed.source) =
      t.text ++ padding g m t u ++ emit g m u.source (us.map Placed.source) := by
  have hi : 4 ≤ Spell.steps g m t.source u.source := by unfold Spell.steps; omega
  have ar : Spell.steps g m t.source u.source - 3 =
      (Spell.steps g m t.source u.source - 4)+1 := by omega
  rw [emit,through_core,Placed.text,padding,ar,List.replicate_succ]
  simp only [List.append_assoc,List.cons_append,List.nil_append]

theorem wire_trace (h : Parked g m S (t::ts)) (r : Routing g m (t::ts) J) :
    ∃ z, Trace (wire J t ts) (emit g m t.source (ts.map Placed.source)) t.start z := by
  induction ts generalizing t with
  | nil =>
    have eq : emit g m t.source [] = t.text := by
      rw [emit,through_core,Placed.text]; rfl
    rw [List.map_nil,eq]
    exact ⟨_,(h.legal t List.mem_cons_self).pad⟩
  | cons u us ih =>
    obtain ⟨z,tail⟩ := ih h.tail r.tail
    rw [wire,List.map_cons,emit_pad]
    exact ⟨z,(h.legal t List.mem_cons_self).pad.bridge
      (r.link t List.mem_cons_self u (by simp)) tail⟩

end CubicHP.Build
