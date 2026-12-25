module

public import SquareFold.Band

/-! Run the same path at two test lengths. Lower lengths suffice for
ordering and points. The second run certifies all uses of free rays. -/
@[expose] public section
namespace SquareFold.Circle

def Rule.basic : Rule → Bool
  | .link | .low | .high | .swap | .right | .left => true
  | _ => false

def Provides (u r : Mask) : Prop :=
  (u.rays.left → r.rays.left) ∧ (u.rays.right → r.rays.right)

namespace Bands
variable {a b x : Data} {l u r : Mask} {q : Rule}

theorem guards (simple : q.basic = true)
    (d : Band a.d b.d x.d) (e : Band a.e b.e x.e) (m : Provides u r)
    (lo : Rule.valid l a q) (hi : Rule.valid u b q) : Rule.valid r x q := by
  obtain ⟨_,_,_,_,_,_⟩ := d
  obtain ⟨_,_,_,_,_,_⟩ := e
  cases q <;> simp only [Rule.basic] at simple <;> try contradiction
  all_goals simp only [Rule.valid,Rule.evenPair,Rule.oddArm] at lo hi ⊢
  · omega
  · omega
  · omega
  · refine ⟨by omega,by omega,by omega,by omega,fun h => m.1 ?_,fun h => m.2 ?_⟩
    · exact hi.2.2.2.2.1 (by omega)
    exact hi.2.2.2.2.2 (by omega)
  · exact ⟨by omega,fun h => m.1 (hi.2.1 (by omega)),m.2 hi.2.2⟩
  exact ⟨by omega,m.1 hi.2.1,fun h => m.2 (hi.2.2 (by omega))⟩

theorem emits (simple : q.basic = true)
    (d : Band a.d b.d x.d) (e : Band a.e b.e x.e) (m : Provides u r) :
    Provides (Rule.out u b q) (Rule.out r x q) := by
  have := d.exact
  have := e.exact
  cases q <;> simp only [Rule.basic] at simple <;> try contradiction
  all_goals simp only [Provides,Rule.out,mask,fresh]
  · exact ⟨fun h => h.imp m.1 (fun _ => by omega),fun h => h.imp m.2 (fun _ => by omega)⟩
  all_goals constructor <;> intro h <;> first | exact h | omega

theorem bonus (simple : q.basic = true)
    (d : Band a.d b.d x.d) (e : Band a.e b.e x.e) :
    Rule.bonus a q = Rule.bonus x q := by
  cases q <;> simp only [Rule.basic] at simple <;> try contradiction
  all_goals simp only [Rule.bonus,d.point,e.point]

variable {n : ℕ} {A B X : Fin n → ℤ} {i j : Fin n}

theorem script (t : Time A B X) {ms : List (Move n)}
    (simple : ms.all (fun m => m.rule.basic) = true) (sup : Provides u r)
    (lo : check A i j l ms = true) (hi : check B i j u ms = true) :
    check X i j r ms = true ∧ price A i j ms = price X i j ms := by
  induction ms generalizing i j l u r with
  | nil => exact ⟨rfl,rfl⟩
  | cons m ms ih =>
    rw [List.all_cons,Bool.and_eq_true] at simple
    rw [check,Bool.and_eq_true,decide_eq_true_eq] at lo hi ⊢
    have d : Band (delta A i j m).d (delta B i j m).d (delta X i j m).d := t _ _ lo.1.1
    have e : Band (delta A i j m).e (delta B i j m).e (delta X i j m).e := t _ _ lo.1.2.2.1
    obtain ⟨ok,eq⟩ := ih simple.2 (emits simple.1 d e sup) lo.2 hi.2
    refine ⟨⟨⟨t.strict lo.1.1,t.strict lo.1.2.1,t.strict lo.1.2.2.1,
      guards simple.1 d e sup lo.1.2.2.2 hi.1.2.2.2⟩,ok⟩,?_⟩
    rw [price,price,bonus simple.1 d e,(t _ _ lo.1.2.1).point,eq]

end Bands

namespace Plan
variable {n : ℕ} {a b g : Fin n → ℕ} {p : Plan n}

def robust (p : Plan n) (a b : Fin n → ℕ) :=
  p.moves.all (fun m => m.rule.basic) && p.accepts a && p.accepts b

theorem robust_sound (h : Bands a b g) (ok : p.robust a b = true) :
    p.accepts g = true ∧ p.value a = p.value g := by
  simp only [robust,accepts,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨pass,eq⟩ := Bands.script (h.clock p.first) ok.1.1
    (show Provides fresh fresh from ⟨id,id⟩) ok.1.2.2 ok.2.2
  refine ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true ?_,pass⟩,?_⟩
  · rw [← (h.arc p.first p.last).parity]
    exact ok.1.2.1
  unfold value
  rw [eq,(h.arc p.last p.first).point]

end Plan
end SquareFold.Circle
