module

public import FccHP.AxialLead

/-! Keep only the interior of the inclusive connector as a spacer.
Its endpoints are adjacent to the two original end letters. -/
@[expose] public section
namespace FccHP.Route
variable {n k L : ℕ} {w : Word} {B : ℤ} {a b x : Site}

structure Insert (L : ℕ) (a b : Site) extends Strand (spacer (L-1)) where
  fromEnd : Near a start
  toStart : Near finish b

theorem Valid.interior {A : Site → Prop} {f : ℤ → Site} (p : Valid f a b L A) (long : 2 ≤ L) :
    ∃ C : Insert L a b, ∀ x ∈ C.walk.occupied, ∃ y, cart y = x ∧ A y ∧ y ≠ a ∧ y ≠ b := by
  have len : (spacer (L-1)).length = L-1 := spacer_length _
  let time (i : Idx (spacer (L-1))) := (i.val : ℤ)+1
  have m (i) : 0 < time i ∧ time i < (L : ℤ) := by unfold time; omega
  let pos i := cart (f (time i))
  have unique : Function.Injective pos := by
    intro i j h
    have e := cart_inj h
    have mi := m i
    have mj := m j
    rcases lt_trichotomy (time i) (time j) with l|l|l
    · exact (p.inj _ _ mi.1.le l mj.2.le e).elim
    · exact Fin.ext (by unfold time at l; omega)
    · exact (p.inj _ _ mj.1.le l mi.2.le e.symm).elim
  let g : Fold (spacer (L-1)) :=
    ⟨pos,fun _ => lattice _,unique,fun i j h => by
      have step := p.step _ (m i).1.le (m i).2
      rw [show time i+1 = time j by unfold time; omega] at step
      exact step⟩
  have pins : g.Pins (cart (f 1)) (cart (f (L-1))) :=
    ⟨by omega,fun i h => congrArg (fun t => cart (f t)) (show time i = 1 by unfold time; omega),
      fun i h => congrArg (fun t => cart (f t)) (show time i = (L : ℤ)-1 by unfold time; omega)⟩
  have a1 := p.step 0 le_rfl (by omega)
  have b1 := p.step ((L:ℤ)-1) (by omega) (by omega)
  rw [p.start] at a1
  rw [sub_add_cancel,p.finish] at b1
  refine ⟨⟨⟨g,_,_,pins⟩,a1,b1⟩,?_⟩
  intro x h
  obtain ⟨i,rfl⟩ := Fold.mem_occupied.mp h
  have h := m i
  refine ⟨f (time i),rfl,p.inside _ h.1.le h.2.le,?_,?_⟩
  · exact fun e => p.inj _ _ le_rfl h.1 h.2.le (p.start.trans e.symm)
  · exact fun e => p.inj _ _ h.1.le h.2 le_rfl (e.trans p.finish.symm)

end FccHP.Route
