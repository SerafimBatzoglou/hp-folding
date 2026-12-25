module

public import SquareFold.LaneDense
public import SquareFold.Refinement

/-! Certify the last orders with two independent ray states. The target
is the requested score, independent of the size of the sample. -/
@[expose] public section
namespace SquareFold
open Circle Circle.Orbit Circle.Partial

namespace Circle.Partial.Refine
variable {n m : ℕ} {c : Fin n → Bool} {g : Fin n → ℕ} {s : Info n}
  {two four : List (Fin n)}

def pay (W : ℕ) (c : Fin n → Bool) : Info n → List (Fin n) → List (Fin n) → Refine n → Bool
  | s,t,f,odd i y z => pay W c (s.yes i) t f y && pay W c (s.no i) t f z
  | s,t,f,even i y z => pay W c s (i::t) f y && pay W c s t (i::f) z
  | s,_,_,simple p => p.test s c && decide (W ≤ p.value s)
  | s,t,f,rich p => ready c s &&
      p.robust (trial c s t f false) (trial c s t f true) &&
      decide (W ≤ p.value (trial c s t f false))

theorem paid {W : ℕ} (v : valid m 0 c g) (f : Fits s two four g) {a : Refine n}
    (h : pay W c s two four a = true) : HitTarget W g := by
  induction a generalizing s two four with
  | simple p =>
    rw [pay,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨ok,le⟩ := Path.validated v f.1 h.1
    exact ⟨_,ok,h.2.trans le⟩
  | rich p =>
    simp only [pay,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨ok,eq⟩ := Plan.robust_sound (trials v f h.1.1) h.1.2
    exact ⟨_,ok,h.2.trans_eq eq⟩
  | odd i y z left right =>
    rw [pay,Bool.and_eq_true] at h
    by_cases e : g i = 1
    · apply left _ h.1
      refine ⟨⟨?_,f.1.2⟩,f.2⟩
      simpa only [Info.yes,List.forall_mem_cons] using And.intro e f.1.1
    apply right _ h.2
    refine ⟨⟨f.1.1,?_⟩,f.2⟩
    simpa only [Info.no,List.forall_mem_cons] using And.intro e f.1.2
  | even i y z left right =>
    rw [pay,Bool.and_eq_true] at h
    by_cases e : g i = 2
    · apply left _ h.1
      refine ⟨f.1,?_,f.2.2⟩
      exact List.forall_mem_cons.mpr ⟨e,f.2.1⟩
    apply right _ h.2
    refine ⟨f.1,f.2.1,?_⟩
    exact List.forall_mem_cons.mpr ⟨e,f.2.2⟩

end Circle.Partial.Refine

namespace Lane
variable {m t k x : ℕ}

def fixedColor (m k x : ℕ) (bit : Bool) (i : Fin (2*m)) : Bool :=
  (lastOrder m k x bit)[i.val]?.getD false

theorem Range.refined {bit : Bool} {tree : Refine (2*m)}
    (a : 0 < m ∧ 1 ≤ k ∧ k ≤ 2*m ∧ weight (2*m-k) x + (if bit then k else 1) = m)
    (ok : Refine.pay t (fixedColor m k x bit) empty [] [] tree) :
    Range m t (lower k x) (upper k x) := by
  intro col gap v can lo hi
  obtain ⟨hm,hk,u,e⟩ := a
  obtain ⟨s,q,z,h⟩ := reserved hm hk u v can lo hi
  have sub : (List.replicate (k-1) bit).Sublist s := by
    rw [List.replicate_sublist_iff]
    cases bit <;> simp at e <;> omega
  have eq : lastOrder m k x bit = List.ofFn col := by
    rw [q,lastOrder]
    have l := bool_counts s
    have r := sub.eq_of_length (by rw [List.length_replicate]; omega)
    rw [r]
  have f : fixedColor m k x bit = col := by
    funext i
    simp [fixedColor,eq,i.isLt]
  rw [f] at ok
  exact Refine.paid v (by simp [Fits,Info.fits,empty]) ok

end Lane
end SquareFold
