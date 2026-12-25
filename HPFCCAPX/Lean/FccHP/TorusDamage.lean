module

public import FccHP.TorusHoles

/-! An uncovered internal edge has only one owner. Every gadget
outside the damaged set therefore obeys the two-phase theorem. -/
@[expose] public section
namespace FccHP.Torus
variable {p q u v x y z : Point} {s t : Side}
variable {n m : ℕ} {M : Scheme n m} {i j : Fin m}
  {a b c : Node n m} {e : Arc n m}
variable {F H : Face n m}
variable {k l r : Index n m}
variable {k' l' r' : Index n m} {c₀ : Selection (count n m)}
  {L : Finset (Fin m)} {A : Finset (Face n m)}

def Damaged (M : Scheme n m) (A : Finset (Face n m)) (i : Fin m) :=
  ∃ p ∈ Finset.univ, ∃ s ∈ Finset.univ, down p ∧ up (across p s) ∧ arc M i p s ∈ holes M A

instance decDamage (M : Scheme n m) (A : Finset (Face n m)) (i : Fin m) :
    Decidable (Damaged M A i) := by unfold Damaged; infer_instance

def broken (M : Scheme n m) (A : Finset (Face n m)) :=
  Finset.univ.filter (Damaged M A)

def onRim (e : Arc n m) := shared e.1.1 ∧ shared e.2.1
instance decOnRim (e : Arc n m) : Decidable (onRim e) := by unfold onRim; infer_instance

theorem broken_count (M : Scheme n m) (A : Finset (Face n m)) :
    (broken M A).card ≤ ((holes M A).filter (fun e => ¬ onRim e)).card := by
  have ex (i : ↥(broken M A)) :
      ∃ p s, down p ∧ up (across p s) ∧ arc M i.val p s ∈ holes M A :=
    by simpa only [Damaged,Finset.mem_univ,true_and] using (Finset.mem_filter.mp i.property).2
  choose q d w using ex
  let f (i : ↥(broken M A)) : ↥((holes M A).filter (fun e => ¬ onRim e)) :=
    ⟨arc M i.val (q i) (d i),Finset.mem_filter.mpr ⟨(w i).2.2,
      fun l => ((shared_iff (w i).1 (d i)).mp l).2 (w i).2.1⟩⟩
  have inj : Function.Injective f := by
    intro i j e
    have l : arc M i.val (q i) (d i) = arc M j.val (q j) (d j) := congrArg Subtype.val e
    obtain ⟨a,b⟩ := arc_coords l
    rw [← a,← b] at l
    exact Subtype.ext (arc_private (w i).1 (w i).2.1 l)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f inj

theorem Packed.intact (h : Packed M A) (full : Full M) (ok : i ∉ broken M A) :
    InternalCover (fun u => upper M i u ∈ A) (fun v => lower M i v ∈ A) := by
  intro p a s b
  have w : arc M i p s ∈ pool M := (pool_iff full).mpr ⟨i,p,s,a,rfl⟩
  have live : arc M i p s ∉ holes M A := fun l =>
    ok (Finset.mem_filter.mpr ⟨Finset.mem_univ _,p,Finset.mem_univ _,s,Finset.mem_univ _,a,b,l⟩)
  obtain ⟨F,u,e⟩ := (covered w).mp live
  constructor
  · intro l r
    exact different M i i p (across p s) (h.unique r l
      (show arc M i p s ∈ lower M i p from in_lower.mpr ⟨rfl,rfl⟩) (in_upper.mpr ⟨rfl,rfl⟩))
  · intro v
    rcases (internal_faces a b).mp ⟨h.legal _ u,e⟩ with rfl|rfl
    · exact (v u).elim
    · exact u

end FccHP.Torus
