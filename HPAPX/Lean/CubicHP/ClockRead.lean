module

public import CubicHP.PacketIndex

/-! Recover the nominal clock at every gate of a packet window, as
    read from the actual data and supply lists, with no padding. -/
@[expose] public section
namespace CubicHP
variable {M w i q : ℕ} {a : Gate} {hit : Fin M → Fin w → Fin 6 → Bool}

def nominal (q : ℕ) := if q = 4 then 2 else q

def dataWidth (a : Gate) : ℕ := if a.hit then 4 else a.width

def firesAt (q : ℕ) : ℕ := if q = 4 then 1 else 0

theorem K_pos (w : ℕ) : 0 < K w := by unfold K; omega

theorem exists_slot (lo : 4 ≤ i) (hi : i < K w) :
    ∃ j : Fin w, ∃ k : Fin 6, i = slot j k := by
  unfold K at hi
  refine ⟨⟨(i-4)/6,by omega⟩,⟨(i-4)%6,by omega⟩,?_⟩
  simp only [slot]
  omega

theorem packet_clock (f : Fin w → Fin 6 → Bool) (idx : (packet f)[i]? = some a) :
    a.width = tick w i ∧ nominal (dataWidth a) = tick w i ∧ firesAt (dataWidth a) = a.hit.toNat := by
  have lt := (List.getElem?_eq_some_iff.mp idx).choose
  rw [packet_length] at lt
  rw [tick,Nat.mod_eq_of_lt lt]
  by_cases hi : i < 4
  · rw [packet,List.getElem?_append_left (show i < preamble.length from hi)] at idx
    have small : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases small with rfl|rfl|rfl|rfl <;> simp [preamble] at idx <;> subst a <;> decide
  · have lo : 4 ≤ i := by omega
    obtain ⟨j,k,rfl⟩ := exists_slot lo lt
    rw [packet_slot] at idx
    obtain rfl := Option.some.inj idx
    rw [ite_eq_right (by omega)]
    cases b : f j k <;> decide

theorem locate_packet (hi : i < K w * M) :
    ∃ j : Fin M, i = K w*j.val + i%K w := by
  refine ⟨⟨i/K w,(Nat.div_lt_iff_lt_mul (K_pos w)).mpr (by rwa [Nat.mul_comm])⟩,?_⟩
  exact (Nat.div_add_mod ..).symm

theorem schedule_clock (idx : (schedule hit)[i]? = some a) :
    a.width = tick w i ∧ nominal (dataWidth a) = tick w i ∧ firesAt (dataWidth a) = a.hit.toNat := by
  have lt := (List.getElem?_eq_some_iff.mp idx).choose
  rw [schedule_length] at lt
  obtain ⟨j,eq⟩ := locate_packet lt
  rw [eq,schedule_at j (Nat.mod_lt _ (K_pos w))] at idx
  have h := packet_clock _ idx
  rwa [tick,Nat.mod_eq_of_lt (Nat.mod_lt i (K_pos w))] at h

theorem data_clock {s : Side} {x y : Name M w} (idx : (data s x y).gates[i]? = some q) :
    nominal q = tick w i := by
  unfold data at idx
  simp only [List.getElem?_map,Option.map_eq_some_iff] at idx
  obtain ⟨a,h,rfl⟩ := idx
  exact (schedule_clock h).2.1

theorem data_slot (s : Side) (x y : Name M w) (p : Fin M) (j : Fin w) (k : Fin 6) :
    (data s x y).gates[K w*p.val+slot j k]? =
      some (if dataHit ⟨s,x p j,y p j⟩ k then 4 else 2) := by
  simp only [data,List.getElem?_map,schedule_at p (slot_lt j k),packet_slot,Option.map_some]

theorem nominal_packet (hit : Fin M → Fin w → Fin 6 → Bool) (p : Fin M)
    (lt : i < K w) (idx : (schedule hit)[K w*p.val+i]? = some a) :
    a.width = tick w i := by
  rw [schedule_at p lt] at idx
  exact (packet_clock _ idx).1

end CubicHP
