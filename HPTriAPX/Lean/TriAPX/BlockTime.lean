module
public import TriAPX.RootTime

/-! Compute starts, block sizes and markers by bounded queries on the
literal HP word. -/
@[expose] public section
namespace TriAPX.Program
open CubicHP.Machine CubicHP.Machine.Stack CubicHP.Amplify Patch Finset Formula

theorem checkCard {U R : Type} {k : U → R} {x : U → Tape}
    {T : U → Type} [∀ u, Fintype (T u)] [∀ u, DecidableEq (T u)]
    (v : ∀ u, Numbering (T u)) (s : ∀ u, Finset (T u))
    (a : Count k x (fun u => (v u).n))
    (h : ∀ (W : Type) (f : W → U) (z : W → Tape) (j : ∀ w, T (f w)),
      Fast (fun w => k (f w)) z (fun w => x (f w)) →
      Count (fun w => k (f w)) z (fun w => ((v (f w)).idx (j w)).val) →
      Check (fun w => k (f w)) z (fun w => j w ∈ s (f w))) :
    Count k x (fun u => (s u).card) := by
  apply (Count.filter v (fun u j => j ∈ s u) a (fun W f z j b c =>
    (h W f z j b c).bit fun _ => decide_eq_true_iff)).congr
  intro u
  simp

namespace Letters
variable {U V R : Type} {k : U → R} {x : U → Tape} {w : U → Word}
  {i j : ∀ u, Idx (w u)}
  (h : Letters k x w)
include h

theorem start (a : Count k x (fun u => (i u).val)) :
    Check k x (fun u => i u ∈ starts (w u)) := by
  apply ((h.hot a).and (h.canStep a).opposite).iff
  intro u
  exact ⟨fun ⟨p,q⟩ => (start_iff p).mpr q,
    fun e => ⟨(mem_filter.mp e).1,(start_iff (mem_filter.mp e).1).mp e⟩⟩

theorem total : Count k x (fun u => (hs (w u)).card) :=
  checkCard (fun u => Numbering.fin (w u).length) (fun u => hs (w u)) h.length
    (fun _ _ _ j src idx => (h.pull src).hot (i := j) idx)

theorem heads : Count k x (fun u => (starts (w u)).card) :=
  checkCard (fun u => Numbering.fin (w u).length) (fun u => starts (w u)) h.length
    (fun _ _ _ j src idx => (h.pull src).start (i := j) idx)

theorem size (a : Count k x (fun u => (i u).val)) :
    Count k x (fun u => (block (w u) (i u)).card) := by
  apply checkCard (fun u => Numbering.fin (w u).length) (fun u => block (w u) (i u)) h.length
  intro W f z j src idx
  have b := h.pull src
  have t := Check.eq (b.rootTime (i := j) idx) (Pins.count_from a src)
  exact ((b.hot (i := j) idx).and (t.iff fun _ => Fin.ext_iff.symm)).iff
    fun _ => by rw [block,mem_filter]

theorem marker (a : Count k x (fun u => (i u).val)) :
    Check k x (fun u => i u ∈ markers (w u)) :=
  ((h.start a).and (Check.lt (.const _ _ 1) (h.size a))).iff fun _ => by rw [markers,mem_filter]

end Letters
end TriAPX.Program
