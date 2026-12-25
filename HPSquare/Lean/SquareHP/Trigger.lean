module

public import SquareHP.Isolation

/-! Within the interval carrying an activation slot, every other spacer
    on every row must have ordinary length. -/
@[expose] public section
namespace SquareHP.Rails.Size.Plan
variable (P : Plan) {l j i a : ℕ}

def place (l a : ℕ) := slot P.size.baseLink (P.size.pitch l) a

theorem active_step (h : Program.Block l) (hj : j < P.size.countF l) (p : AtActivation j a)
    (r : Fin 5) : P.program.intra (l+r.val) (P.place l a) = P.activation l r.val j := by
  rw [P.read h (by omega)]
  rcases p with rfl|rfl
  · exact (P.list_active l r.val hj).1
  · exact (P.list_active l r.val hj).2

variable (f : Fold P.word) (low : 672*(P.size.ceiling-f.score) < P.size.mobile)
  (h : Program.Block l)

structure Trigger (j i a : ℕ) (r : Fin 5) : Prop where
  valid : j < P.size.countF l
  pos : AtActivation j a
  kept : (P.program.grid f low h).Kept P.size.baseLink (P.size.pitch l) j
  held : (P.program.grid f low h r).Holds i (P.place l a)

theorem trigger_exists (hj : j < P.size.countF l) (p : AtActivation j a)
    (K : (P.program.grid f low h).Kept P.size.baseLink (P.size.pitch l) j) (r : Fin 5) :
    ∃ i, P.Trigger f low h j i a r := by
  obtain ⟨u,v⟩ := P.size.activation_inside h hj p
  exact ⟨_,hj,p,K,P.program.grid_find f low h r u v⟩

namespace Trigger
variable {P f low h} {r : Fin 5} (T : P.Trigger f low h j i a r)
include T

theorem ordinary (b : Fin 5) {x : ℕ} (u : (P.program.grid f low h b).Holds i x)
    (ne : x ≠ P.place l a) : P.program.intra (l+b.val) x = 118 := by
  rw [P.read h (by omega),listStep,Size.kind]
  split
  next eq =>
    have z := T.kept.isolate T.pos T.held (eq ▸ u :
      (P.program.grid f low h b).Holds i (slot P.size.baseLink (P.size.pitch l)
        ((x-P.size.baseLink)/P.size.pitch l)))
    exact False.elim (ne (eq.trans (congrArg (slot P.size.baseLink (P.size.pitch l)) z)))
  next => rfl

theorem allowed (b : Fin 5) {M : ℕ}
    (bound : (P.program.grid f low h b).Holds i (P.place l a) → P.activation l b.val j ≤ 118+M) :
    (P.program.intervalLength f low h b i : ℤ) ≤ P.size.ordinaryMass + M := by
  have count : ((P.size.width l:ℤ)*118 + (M:ℤ)) ≤ P.size.ordinaryMass + M := by
    have := (P.size.bounds l).2
    unfold ordinaryMass
    omega
  apply le_trans _ count
  let R := P.program.grid f low h b
  let d := P.program.intra (l+b.val)
  have ok : i+1 < (P.program.centers f l).card := T.held.1
  by_cases u : R.Holds i (P.place l a)
  · have step : d (P.place l a) ≤ 118+M := by
      rw [show d (P.place l a) = P.activation l b.val j from P.active_step h T.valid T.pos b]
      exact bound u
    have cost := R.upper d ok step (fun _ v ne => (T.ordinary b v ne).le)
    change (R.mass d i : ℤ) ≤ _
    omega
  · have cost := R.budget d ok 0 le_rfl
      (fun x v gt => False.elim ((not_lt_of_ge
        (show d x ≤ 118 from (T.ordinary b v (fun e => u (e ▸ v))).le)) gt))
      (fun x _ v _ gt _ => False.elim ((not_lt_of_ge
        (show d x ≤ 118 from (T.ordinary b v (fun e => u (e ▸ v))).le)) gt))
    change (R.mass d i : ℤ) ≤ _
    omega

theorem center : (P.program.intervalLength f low h 2 i : ℤ) ≤ P.size.ordinaryMass := by
  have a := T.allowed 2 (M := 0) (fun _ => by simp [activation])
  rwa [Nat.cast_zero,add_zero] at a

theorem inner_load (row : r = 1 ∨ r = 3) :
    (P.z l j)^2+118+2*P.rise+2 ≤ P.program.intervalLength f low h r i := by
  have e := (P.program.grid f low h r).contains (P.program.intra (l+r.val)) T.held
  rw [P.active_step h T.valid T.pos,activation] at e
  rcases row with rfl|rfl <;> exact e

end Trigger
end SquareHP.Rails.Size.Plan
