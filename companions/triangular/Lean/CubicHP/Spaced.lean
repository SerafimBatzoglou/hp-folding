module

public import CubicHP.Tips

/-! All padded pieces remain jointly self-avoiding. The proof uses
    the six free rays per cross and the two separate tip injections. -/
@[expose] public section
namespace CubicHP.Build
variable {g m : ℕ} {ts : List Placed} {S : Set Rail} {t : Placed}

theorem Parked.tail (h : Parked g m S (t::ts)) : Parked g m S ts := by
  have incl (a : Cell) (ha : a ∈ contents ts) : a ∈ contents (t::ts) :=
    List.mem_append_right _ ha
  have single := h.single
  rw [Single,contents,List.flatMap_cons,List.map_append,List.nodup_append] at single
  exact ⟨fun u hu => h.legal _ (List.mem_cons_of_mem _ hu),single.2.1,
    (List.nodup_cons.mp h.starts).2,(List.nodup_cons.mp h.stops).2,
    fun a ha => h.inside _ (incl a ha),
    fun u hu a ha => h.clear _ (List.mem_cons_of_mem _ hu) _ (incl a ha)⟩

theorem part_mem {a : Cell} : a ∈ t.padded ↔
    a = (Letter.P,t.start) ∨ a = (Letter.P,t.stop) ∨ a ∈ t.piece := by
  simp only [Placed.padded,List.mem_append,List.mem_singleton]
  tauto

theorem Parked.apart (h : Parked g m S (t::ts)) {u : Placed} (hu : u ∈ ts)
    {a b : Cell} (ha : a ∈ t.padded) (hb : b ∈ u.padded) : a.2 ≠ b.2 := by
  have ht : t ∈ t::ts := List.mem_cons_self
  have hv : u ∈ t::ts := List.mem_cons_of_mem _ hu
  have ne (f : Placed → Rail) (nd : ((t::ts).map f).Nodup) : f t ≠ f u :=
    fun e => (List.nodup_cons.mp nd).1 (List.mem_map.mpr ⟨u,hu,e.symm⟩)
  have mem {v : Placed} (m : v ∈ t::ts) {c : Cell} (k : c ∈ v.piece) :
      c ∈ contents (t::ts) := List.mem_flatMap.mpr ⟨v,m,k⟩
  rcases part_mem.mp ha with rfl|rfl|a' <;> rcases part_mem.mp hb with rfl|rfl|b'
  · exact fun e => ne _ h.starts (congrArg Prod.snd e)
  · exact Ne.symm (h.legal u hv).different
  · exact Ne.symm (h.no_start ht (mem hv b'))
  · exact (h.legal t ht).different
  · exact fun e => ne _ h.stops (congrArg Prod.snd e)
  · exact Ne.symm (h.no_stop ht (mem hv b'))
  · exact h.no_start hv (mem ht a')
  · exact h.no_stop hv (mem ht a')
  · have single := h.single
    rw [Single,contents,List.flatMap_cons,List.map_append,List.nodup_append] at single
    exact single.2.2 _ (List.mem_map_of_mem a') _
      (List.mem_map_of_mem (List.mem_flatMap.mpr ⟨u,hu,b'⟩))

theorem Parked.first_single (h : Parked g m S (t::ts)) : Single t.padded := by
  have single := h.single
  rw [Single,contents,List.flatMap_cons,List.map_append,List.nodup_append] at single
  exact h.padded_single List.mem_cons_self single.1

end CubicHP.Build
