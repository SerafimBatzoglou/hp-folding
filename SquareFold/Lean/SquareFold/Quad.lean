module

public import SquareFold.Arc
public import SquareFold.Plan

/-! Two-rung witnesses. If the four ranks alternate, switch both
arms. Otherwise slide right. The only losses that remain possible
are marked spacings on the listed neighboring pairs. -/
@[expose] public section
namespace SquareFold.Circle
open Rung

variable {n m j : ℕ} {c : Fin n → Bool} {g : Fin n → ℕ}

def risk (i k : Fin n) : List (Fin n) := if next i = k then [i] else []

def lost (g : Fin n → ℕ) (l : List (Fin n)) :=
  (l.filter (fun i => g i == 1)).length

theorem lost_append (g : Fin n → ℕ) (l r : List (Fin n)) :
    lost g (l++r) = lost g l + lost g r := by simp [lost]

theorem paid_arc (p : ∀ i, 0 < g i) {i k : Fin n} (l : 0 < dist g i k) :
    1 ≤ Layer.point (dist g i k) + lost g (risk i k) := by
  by_cases h : dist g i k = 1
  · obtain ⟨e,a⟩ := adjacent_rank p h
    simp [risk,lost,e,a,h,Layer.point]
  rw [Layer.point,ite_eq_left (by omega)]
  omega

structure Quad (n : ℕ) where
  a : Fin n
  x : Fin n
  y : Fin n
  b : Fin n
deriving Repr

namespace Quad

def Good (q : Quad n) (c : Fin n → Bool) : Prop :=
  0 < turn q.a q.x ∧ turn q.a q.x < turn q.a q.y ∧
  turn q.a q.y < turn q.a q.b ∧ c q.a ≠ c q.b ∧ c q.x ≠ c q.y

instance (q : Quad n) (c : Fin n → Bool) : Decidable (q.Good c) := by
  unfold Good; infer_instance

def plan (q : Quad n) (c : Fin n → Bool) : Plan n :=
  ⟨q.a,q.b,⟨if c q.a = c q.x then .right else .swap,q.x,q.y,q.x,q.y⟩,[]⟩

def power (q : Quad n) (c : Fin n → Bool) := if c q.a = c q.x then 3 else 4

def exposed (q : Quad n) (c : Fin n → Bool) :=
  risk q.x q.y ++ risk q.b q.a ++
    (if c q.a = c q.x then [] else risk q.a q.x ++ risk q.y q.b)

theorem works {q : Quad n} (v : valid m j c g) (h : q.Good c) :
    (q.plan c).accepts g = true ∧ q.power c ≤ (q.plan c).value g + lost g (q.exposed c) := by
  obtain ⟨ax,xy,yb,ab,uv⟩ := h
  have pos := v.2.2.1
  have o := (arc_parity v q.a q.b).not.mpr ab
  have l := arc_parity v q.a q.x
  have u := (arc_parity v q.x q.y).not.mpr uv
  have d : 0 < dist g q.a q.x := by have := turn_le pos q.a q.x; omega
  have e := arc_inc pos xy
  have f := arc_inc pos yb
  have s := order_turn g _ _ _ xy
  have t := order_turn g _ _ _ yb
  have h₁ := paid_arc pos (i := q.x) (k := q.y) (by omega)
  have h₂ := paid_arc pos (dist_pos pos (show q.b ≠ q.a by
    intro eq; exact ab (congrArg c eq.symm)))
  have h₃ := paid_arc pos d
  have h₄ := paid_arc pos (i := q.y) (k := q.b) (by omega)
  by_cases col : c q.a = c q.x
  · have even := l.mpr col
    simp only [plan,Plan.accepts,Plan.value,Plan.moves,power,exposed,col,↓reduceIte,check,
      Bool.and_true,Bool.and_eq_true,decide_eq_true_eq,price,Nat.add_zero,Test,delta,dist_self,
      sub_zero,Rule.valid,Rule.evenPair,Rule.bonus,fresh,mask,t,s,List.append_nil,lost_append]
    refine ⟨⟨by omega,by omega,e,f,⟨by omega,by omega,by omega,by omega⟩,
      fun _ => trivial,trivial⟩,by omega⟩
  · have odd := l.not.mpr col
    simp only [plan,Plan.accepts,Plan.value,Plan.moves,power,exposed,col,↓reduceIte,check,
      Bool.and_true,Bool.and_eq_true,decide_eq_true_eq,price,Nat.add_zero,Test,delta,dist_self,
      sub_zero,Rule.valid,Rule.bonus,fresh,mask,t,s,lost_append]
    refine ⟨⟨by omega,by omega,e,f,by omega,by omega,by omega,by omega,
      fun _ => trivial,fun _ => trivial⟩,by omega⟩

end Quad
end SquareFold.Circle
