module
public import Ratio.Links

/-! Extension soundness for a single step of the finite certificate. -/
@[expose] public section
namespace Ratio.Band.Links
open Lanes Pack

variable (L : Links)
def reward (w : ℕ) := L.child.read (target w) + fill width (3*credited w)
def payments (t : ℕ) : List ℕ → ℕ
  | [] => meets width (fill width 4) t
  | w::ws => meets width (L.reward w) t ||| payments t ws

def pays (i : ℕ) (k : Flag) : Bool :=
  let ws := (L.parent.row i).list k
  ws.all (matchesEdge i k) && every L.child.count (L.payments (L.due i k) ws)

def rowTest (i : ℕ) := Nat.beq (L.parent.read i) 0 ||
  (proper width (L.parent.read i) && L.pays i .zero && L.pays i .short && L.pays i .long)

structure Checked : Prop extends L.Routed where
  rows : Pack.Valid L.rowTest id 7227

variable {L} (r : L.Routed)

include r in
theorem payment {i t : ℕ} {k : Flag} {x : ℕ} (hx : x < width)
    (bounded : Bounded width t 511) (large : 98 ≤ get t x)
    {ws : List ℕ} (ok : ws.all (matchesEdge i k))
    (on : bit (L.payments t ws) x) :
    ∃ j v y, mobile.edge i k j v ∧ L.child.value x j = some y ∧
      (get t x : ℤ) ≤ 3*v + y + 115 := by
  induction ws with
  | nil =>
    rw [payments,bit_meets (fill_bound (by decide) (by decide) _) bounded hx,
      get_fill (by decide) _ _ hx] at on
    omega
  | cons w ws ih =>
    obtain ⟨pass,rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨edge,cap⟩ := matchesEdge_ok pass
    have b := r.old.bounded (target w)
    rw [payments,bit_or,Bool.or_eq_true] at on
    rcases on with one|more
    · rw [reward,bit_meets (plus_bound b (by omega)) bounded hx,plus_const b (by omega) hx] at one
      have ne : get (L.child.read (target w)) x ≠ 0 := by omega
      refine ⟨_,_,(get (L.child.read (target w)) x : ℤ) - 115,edge,?_,by omega⟩
      simp [Level.value,ne]
    · exact ih rest more

theorem Checked.transfer (h : L.Checked) {x i : ℕ} (hx : x < L.child.count)
    {z : ℤ} (k : Flag) (e : L.parent.value (L.owner k x) i = some z) :
    ∃ j v y, mobile.edge i k j v ∧ L.child.value x j = some y ∧
      z + (get (L.fee k) x : ℤ) ≤ 3*v + y := by
  obtain ⟨hi,ne,b,rfl⟩ := h.new.claim (h.parent_slot hx k).1 e
  have p : L.rowTest i := h.rows i hi
  simp only [rowTest,Bool.or_eq_true,Nat.beq_eq,ne,false_or,Bool.and_eq_true] at p
  have a : L.pays i k := by cases k; exact p.1.1.2; exact p.1.2; exact p.2
  obtain ⟨offers,all⟩ := Bool.and_eq_true_iff.mp a
  have xw := hx.trans_le h.old.small
  have large : 98 ≤ get (L.due i k) x := by rw [h.sum k i xw]; omega
  obtain ⟨j,v,y,edge,entry,amount⟩ := payment h.toRouted xw
    (h.bound k i) large offers (all_bits all x hx)
  rw [h.sum k i xw] at amount
  exact ⟨j,v,y,edge,entry,by omega⟩

theorem increment {w : Flags} {x : ℕ} (h : L.Routed) (k : Flag)
    (fresh : L.fresh = true ↔ w = []) (m : L.child.Real w x) :
    Level.Bill (k::w) = get (L.fee k) x + Level.Bill w := by
  rw [h.cost k m.1,m.2.1]
  unfold Level.Bill
  rw [budget]
  cases w with
  | nil => simp [fresh.mpr rfl,budget,right]
  | cons a w =>
    rw [ite_eq_right (by simp [fresh]),right]
    omega

theorem Checked.advance {w : Flags} {x : ℕ} (h : L.Checked) (k : Flag)
    (fresh : L.fresh = true ↔ w = []) (m : L.child.Real w x) :
    L.parent.Real (k::w) (L.owner k x) := by
  obtain ⟨b,t⟩ := h.parent_slot m.1 k
  refine ⟨b,by rw [t]; cases k <;> rfl,?_⟩
  intro i z e
  obtain ⟨j,v,y,edge,entry,pay⟩ := h.transfer m.1 k e
  obtain ⟨s,path,credit⟩ := m.2.2 j y entry
  refine ⟨v+s,.cons edge path,?_⟩
  rw [increment h.toRouted k fresh m]
  omega

end Ratio.Band.Links
