module

public import CubicHP.StackTransition

/-! Both ways between the stack programs and standard single-tape computation on promised inputs. -/
@[expose] public section
namespace CubicHP.Machine.Stack

open NPComplete.CookLevin Sim Polynomial
variable {U V R : Type} {k : U → R} {x y : U → Tape}

namespace Simulate

theorem fast (M : Computer) {t : U → ℕ} (ht : Bounds k x t)
    (h : ∀ u, MachineOutputsInTime M.M (tapeSymbols (x u)) (tapeSymbols (y u)) (t u)) :
    Fast k x y := by
  choose n le live stop out using fun u => simulation (M := M) (h u)
  let c (u : U) (i : ℕ) := (input M (x u)).atTime i
  let s (u : U) (i : ℕ) := if i ≤ n u then (c u i).encode else y u
  have base : Fast k x (fun u => s u 0) := by
    apply Fast.congr (Readable.input_fast M k x)
    intro u
    simp [s,c]
  have len : Bounds k x n := by
    intro r
    obtain ⟨P,b⟩ := ht r
    exact ⟨P,fun u e => (le u).trans (b u e)⟩
  have space : RangeBound k x n s := by
    intro r
    obtain ⟨P,b⟩ := len r
    refine ⟨C (2*Fintype.card (State M)) + C 6*(X+P) + C 5,fun u e i hi => ?_⟩
    have sc : (c u i).size ≤ (x u).length+i := by
      simpa only [c,input,Row.size,tapeSymbols,List.length_nil,List.length_map,Nat.zero_add]
        using (input M (x u)).bounded i
    simp only [s,hi,ite_true,eval_add,eval_mul,eval_C,eval_X]
    have := b u e
    exact (c u i).length.trans (by omega)
  have step : Fast (fun v : Visit n => k v.1) (fun v => s v.1 v.2.val)
      (fun v => tick (s v.1) (n v.1) v.2.val) := by
    have a : Readable (fun v : Visit n => k v.1) (fun v => s v.1 v.2.val)
        (fun v => c v.1 v.2.val) := by
      apply Fast.congr (Fast.refl _ _)
      intro v
      simp [s,Nat.le_of_lt_succ v.2.isLt]
    apply a.step.congr
    rintro ⟨u,⟨i,hi⟩⟩
    change (c u i).answer = decide (i < n u) :: s u (i+1)
    by_cases l : i < n u
    · rw [Row.live _ (live u i l),decide_eq_true l]
      simp only [s,show i+1 ≤ n u from l,ite_true,c,Row.succ]
    · have e : i = n u := by omega
      subst i
      rw [Row.done _ (stop u)]
      simp [s,c,out u,input_bits]
  exact (Fast.iterate base len space step).congr fun u => by simp [s]

end Simulate

theorem of_poly (k : U → R) {b : V → Tape} {f : U → V} (h : Poly x b f) :
    Fast k x (fun u => b (f u)) := by
  obtain ⟨m⟩ := h
  exact Simulate.fast m.toTM0ComputableAux (t := fun u => m.time.eval (x u).length)
    (fun _ => ⟨m.time,fun _ _ => le_rfl⟩) m.outputsFun

theorem of_computes {b : V → Tape} {f : U → V} (h : Computes x b f) :
    Fast id x (fun u => b (f u)) := by
  obtain ⟨m⟩ := h
  choose q t run halt using m.outputsFun
  refine Simulate.fast m.toTM0ComputableAux (t := t) ?_ fun u =>
    ⟨q u,t u,le_rfl,run u,halt u⟩
  intro r
  refine ⟨C (t r),fun u e => ?_⟩
  change u = r at e
  rw [eval_C,e]

theorem poly_iff {b : V → Tape} {f : U → V} :
    Poly x b f ↔ Fast (fun _ => ()) x (fun u => b (f u)) :=
  ⟨of_poly _,Fast.poly ()⟩

theorem computes_iff {b : V → Tape} {f : U → V} :
    Computes x b f ↔ Fast id x (fun u => b (f u)) :=
  ⟨of_computes,Fast.computes⟩

end CubicHP.Machine.Stack
