module

public import SquareHP.RecoveryCost

/-! Choose a home by label order. No uniqueness or ordering of
    physical frames is required to define or justify the choice. -/
@[expose] public section
namespace SquareHP.Strip
open Frames Occupancy

def Section.Hit (s t : Section) (a : ℤ) :=
  ¬Disjoint (Finset.Ico s.lo s.hi) (t.Trim a)

instance (s t : Section) (a : ℤ) : Decidable (s.Hit t a) := by
  unfold Section.Hit
  infer_instance

namespace Frames
variable {ι : Type} [LinearOrder ι]

def candidates (F D : Finset ι) (S : ι → Section) (a : ℤ) (i : ι) :=
  (F \ D).filter fun k => (S i).Hit (S k) a

def home (F D : Finset ι) (S : ι → Section) (a : ℤ) (i : ι) :=
  let J := candidates F D S a i
  if h : J.Nonempty then J.min' h else i

variable {F D T C : Finset ι} {S : ι → Section} {a : ℤ} {i : ι}

theorem home_hit (m : i ∈ T ∪ C) (n : i ∉ absent F T C D S a) :
    home F D S a i ∈ F ∧ home F D S a i ∉ D ∧ (S i).Hit (S (home F D S a i)) a := by
  obtain ⟨w,g⟩ := not_or.mp (mt Finset.mem_union.mpr n)
  obtain ⟨k,b,u,x,h,l⟩ := meets m w g
  have e : (candidates F D S a i).Nonempty :=
    ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨b,u⟩,fun c => Finset.disjoint_left.mp c h l⟩⟩
  have z : home F D S a i ∈ candidates F D S a i := by
    simp only [home,dite_eq_left e]
    exact Finset.min'_mem _ _
  obtain ⟨c,t⟩ := Finset.mem_filter.mp z
  exact ⟨(Finset.mem_sdiff.mp c).1,(Finset.mem_sdiff.mp c).2,t⟩

structure Rules (F T C D : Finset ι) (S : ι → Section) (a : ℤ) (triple : ι → Finset ι) : Prop where
  size : ∀ k ∈ F, (triple k).card = 3
  label : ∀ k ∈ F, k ∉ D → ∀ i ∈ T, i ∉ D → (S i).Hit (S k) a → i ∈ triple k
  single : ∀ k ∈ F, k ∉ D → ∀ i ∈ C, i ∉ D → (S i).Hit (S k) a →
    ∀ j ∈ C, j ∉ D → (S j).Hit (S k) a → i = j
  separate : ∀ k ∈ F, k ∉ D → ∀ i ∈ C, i ∉ D → (S i).Hit (S k) a →
    ∀ j ∈ T, j ∉ D → ¬(S j).Hit (S k) a

theorem Rules.place {triple : ι → Finset ι} (R : Rules F T C D S a triple) :
    Placement F (T \ absent F T C D S a) (C \ absent F T C D S a) triple (home F D S a) := by
  have token (j) (m : j ∈ T \ absent F T C D S a) :=
    home_hit (Finset.mem_union_left C (Finset.mem_sdiff.mp m).1) (Finset.mem_sdiff.mp m).2
  have cover (j) (m : j ∈ C \ absent F T C D S a) :=
    home_hit (Finset.mem_union_right T (Finset.mem_sdiff.mp m).1) (Finset.mem_sdiff.mp m).2
  have live (B : Finset ι) (j) (m : j ∈ B \ absent F T C D S a) : j ∈ B ∧ j ∉ D :=
    ⟨(Finset.mem_sdiff.mp m).1,fun n => (Finset.mem_sdiff.mp m).2 (Finset.mem_union_left _ n)⟩
  refine ⟨R.size,fun j m => (token j m).1,fun j m => (cover j m).1,?_,?_,?_⟩
  · intro j m
    obtain ⟨u,v,t⟩ := token j m
    exact R.label _ u v j (live _ j m).1 (live _ j m).2 t
  · intro i m j n e
    obtain ⟨u,v,t⟩ := cover i m
    exact R.single _ u v i (live _ i m).1 (live _ i m).2 t j
      (live _ j n).1 (live _ j n).2 (by rw [e]; exact (cover j n).2.2)
  intro i m j n e
  obtain ⟨u,v,t⟩ := cover i m
  apply R.separate _ u v i (live _ i m).1 (live _ i m).2 t j (live _ j n).1 (live _ j n).2
  rw [e]
  exact (token j n).2.2

end Frames
end SquareHP.Strip
