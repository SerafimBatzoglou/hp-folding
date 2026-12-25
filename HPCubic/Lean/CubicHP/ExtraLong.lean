module

public import CubicHP.ExtraIndex

/-! Build the certificate clock for any admissible height. The
only finite input needed is an atlas meeting the gap specification. -/
@[expose] public section
namespace CubicHP.Ratio.Elastic
open Weave

namespace Chain
variable {H : ℕ → Prop} {t : Clock} {i n : ℕ} {gs bs : List Spec}

theorem append (p : Chain H t i gs) (r : Chain H t (i+gs.length) bs) :
    Chain H t i (gs++bs) := by
  induction gs generalizing i with
  | nil => exact r
  | cons g gs ih =>
    rw [Chain] at p
    rw [List.length_cons,show i+(gs.length+1) = i+1+gs.length by omega] at r
    rw [List.cons_append,Chain]
    exact ⟨p.1,ih p.2 r⟩

theorem range {a : ℕ → Spec}
    (p : ∀ k < n, Span H (t (i+k)) (t (i+k+1)) (a k)) :
    Chain H t i ((List.range n).map a) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [List.range_succ,List.map_append]
    apply append (ih (fun k l => p k (by omega)))
    rw [List.length_map,List.length_range]
    exact ⟨p n (by omega),trivial⟩

end Chain

namespace Extra
variable {H : ℕ → Prop} {u v : Clock} {q d : ℕ}

theorem slots_length (q k : ℕ) (l : 1 ≤ q) : (slots q k).length = 2*q+3 := by
  simp [slots]; omega

theorem atU (d : ℕ) (u v : Clock) {i : ℕ} (l : i < q) :
    times q d u v (i+1) = u i := by simp [times,show i+1 ≤ q from l]

theorem atV (d : ℕ) (u v : Clock) {i : ℕ} (p : 0 < i) (l : i ≤ q+2) :
    times q d u v (q+i) = v i := by
  rw [times,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),
    Nat.add_sub_cancel_left]

theorem atD (q d : ℕ) (u v : Clock) : times q d u v (2*q+3) = d := by
  rw [times,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]

namespace Long
variable (a : Long H q d u v)
include a

theorem firstSeg :
    Span H (times q d u v 0) (times q d u v 1) (2,0) := by
  rw [atU (i := 0) _ _ _ (by have := a.low; omega),a.first]
  exact ⟨a.p.first,le_refl 2,by simp [times]⟩

theorem primarySeg :
    Chain H (times q d u v) 1 ((List.range (q-1)).map (early (index q u v))) := by
  apply Chain.range
  intro i l
  rw [Nat.add_comm 1 i,atU _ _ _ (by omega),atU _ _ _ (by omega)]
  exact a.primary l

theorem switchSeg :
    Span H (times q d u v q) (times q d u v (q+1)) (3,1) := by
  have := a.low
  have e : times q d u v q = u (q-1) := by
    rw [times,ite_eq_right (by omega),ite_eq_left le_rfl]
  rw [e,atV _ _ _ (by omega) (by omega)]
  have x := a.p.early (q-1) (by omega)
  have := (a.p.late 0 (by omega)).2.1
  have := (a.p.late 1 (by omega)).2.1
  have := a.p.cross (q-1) (by omega) 0 (by omega)
  have := a.p.right 0 1 (by omega) (by omega)
  refine ⟨x.2.2,by omega,?_⟩
  simp only [one_mul]; omega

theorem secondarySeg : Chain H (times q d u v) (q+1)
    ((List.range (q+1)).map (late q (index q u v))) := by
  apply Chain.range
  intro i l
  rw [show q+1+i = q+(i+1) by omega, show q+(i+1)+1 = q+(i+2) by omega,
    atV _ _ _ (by omega) (by omega), atV _ _ _ (by omega) (by omega)]
  exact a.secondary l

theorem lastSeg :
    Span H (times q d u v (2*q+2)) (times q d u v (2*q+3)) (5,1) := by
  rw [atD,show 2*q+2 = q+(q+2) by omega,atV _ _ _ (by omega) le_rfl]
  have x := a.p.late (q+2) (by omega)
  have := a.last
  have := a.p.parity
  refine ⟨x.2.2,by omega,?_⟩
  simp only [one_mul]; omega

theorem stamps :
    Stamps H d (times q d u v) (slots q (index q u v)) := by
  have := a.low
  apply Chain.stamps rfl
  · rw [slots_length _ _ (by omega),atD]
  unfold slots
  have l := a.primarySeg
  have r := a.secondarySeg
  rw [List.append_assoc,List.append_assoc,List.append_assoc,List.cons_append,
    List.nil_append,Chain]
  refine ⟨a.firstSeg,Chain.append l ?_⟩
  rw [List.length_map,List.length_range,show 0+1+(q-1) = q by omega,
    List.cons_append,List.nil_append,Chain]
  refine ⟨a.switchSeg,Chain.append r ?_⟩
  rw [List.length_map,List.length_range,show q+1+(q+1) = 2*q+2 by omega]
  exact ⟨a.lastSeg,trivial⟩

end Long

def lookup (ts : List (List Route)) (q k : ℕ) : Route := (ts[q]?.getD [])[k]?.getD []

def longPath (ts : List (List Route)) (q d : ℕ) (u v : Clock) : Line :=
  draw (lookup ts q (index q u v)) (times q d u v)

theorem long_ok {ts : List (List Route)} (cert : Atlas ts) (a : Long H q d u v) :
    Template false false false d H (2*q+1) (longPath ts q d u v) := by
  obtain ⟨_,w⟩ := cert q a.low a.high _ a.bound
  exact verified w a.stamps

end Extra
end CubicHP.Ratio.Elastic
