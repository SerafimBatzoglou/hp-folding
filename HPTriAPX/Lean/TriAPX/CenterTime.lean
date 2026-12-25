module
public import TriAPX.RimTime

/-! Recover the two independent minima used by readCenter, without
finding any enclosed lattice sites. -/
@[expose] public section
namespace TriAPX.Program
open CubicHP.Machine CubicHP.Machine.Stack CubicHP.Amplify Patch Finset Formula
namespace RimTime
variable {U V R : Type} {k : U → R} {x : U → Tape} {C : U → TriAPX.Circuit} (h : RimTime k x C)
include h

theorem minimum (g : Site → ℤ)
    (project : ∀ {W : Type} {k : W → R} {z : W → Tape} {b : W → Site},
      Location k z b → Signed k z (fun w => g (b w))) :
    Signed k x (fun u => ((C u).rim.image g).min' ((C u).nonempty.image g)) := by
  choose j e a using fun u => firstLow (C u) g
  have t : Count k x (fun u => (j u).val) := by
    apply Count.locate (fun u => Numbering.fin (C u).len) j h.len
    intro W f z i src idx
    have r := project (h.get W f z (fun w => (i w).val) src idx)
    have n := Pins.count_from h.len src
    have b := Check.all (fun w => Numbering.fin (C (f w)).len)
      (fun w l => g ((C (f w)).p (i w).val) < g ((C (f w)).p l.val) ∨
        (g ((C (f w)).p (i w).val) = g ((C (f w)).p l.val) ∧ (i w).val ≤ l.val)) n (by
      intro L m y l s d
      have v := project (h.get L (f ∘ m) y (fun u => (l u).val) (s.trans (src.pull m)) d)
      have p := r.pull s
      exact (p.lt v).or ((p.eq v).and (Check.le (Pins.count_from idx s) d)))
    exact b.bit fun u => decide_eq_true_iff.trans (uniqueLow (e (f u))).symm
  exact (project (h.get U id x _ (.refl _ _) t)).congr a

theorem center {r : U → ℤ} (s : Signed k x r) :
    Location k x (fun u => (C u).readCenter (r u)) :=
  ⟨(h.minimum Prod.fst (fun t => t.hor)).add s,
    (h.minimum Prod.snd (fun t => t.ver)).add s⟩

end RimTime
end TriAPX.Program
