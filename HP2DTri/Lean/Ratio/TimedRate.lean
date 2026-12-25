module
public import Ratio.Compile

/-! Independent of certificate B, the all-length policy gives the
asymptotic guarantee and the exact bound from 73 H letters onward. -/
@[expose] public section
namespace Ratio
open Cost Letter

def Large (w : Word) (s t : ℕ) :=
  5*t ≤ 7*s+39 ∧ (73 ≤ w.count H → 2*t ≤ 3*s)

def LargeResult :=
  ∃ solve : Solver, Timed solve ∧ ∀ w (g : Fold w), Large w (solve w).score g.score

theorem large_of_rate {l r : ℕ} {ns : List ℕ} {s : ℕ} (rate : Rate (ns.map flag) s)
    (f : Fold (spell l ns r)) : Large (spell l ns r) s f.score := by
  cases ns with
  | nil =>
    rw [f.small (by simp)]
    unfold Large
    omega
  | cons n ns =>
    have cap := f.conflict_gaps
    have := left_ge ((n::ns).map flag)
    have := right_ge ((n::ns).map flag)
    constructor
    · unfold Rate at rate
      omega
    · intro bound
      rw [spell_count] at bound
      have p := rate.long (by rw [List.length_map];omega)
      unfold Paid at p
      omega

namespace Policy
open Machine.Stack
variable {A B : Type} [Fintype A] [Fintype B] {D : Policy A B}

def family {U : Type} (w : U → Word) :=
  ∃ out : U → Bits, Writes (fun i => letters (w i)) out ∧ ∀ i,
    ∃ f : Fold (w i), output f = out i ∧ ∀ g : Fold (w i), Large (w i) f.score g.score

theorem Sufficient.positive (ok : D.Sufficient) {U : Type} {w : U → Word}
    (pos : ∀ i, (w i).count H ≠ 0) : family w := by
  have parseable : ∀ i, ∃ l ns r, w i = spell l ns r := by
    intro i
    rcases parse (w i) with ⟨l,eq⟩|h
    · exact (pos i (by simp [eq])).elim
    · exact h
  choose l s r e using parseable
  rw [funext e]
  have src : Reads (fun i => letters (spell (l i) (s i) (r i)))
      (fun i => spell (l i) (s i) (r i)) := Writes.input _
  refine ⟨_,D.render_time src.parseTime encode,?_⟩
  intro i
  obtain ⟨t,a,b⟩ := ok ((s i).map flag)
  obtain ⟨walk,credit⟩ := Plan.realize a (l i) (r i)
  refine ⟨walk.fold,by rw [output,walk.moves],fun f => ?_⟩
  exact large_of_rate (by unfold Rate at *; omega) f

theorem Sufficient.all (ok : D.Sufficient) : LargeResult := by
  have read : Reads letters id := Writes.input _
  obtain ⟨b,t,e⟩ := read.count.eq (.lit _ 0)
  have branches : ∀ a : Bool, family (fun w : {v // b v = a} => w.val) := by
    rintro (_|_)
    · exact ok.positive fun w h => by have := (e w.val).mpr h; simp [w.property] at this
    · have pol := Solution.polarOnly
        (read.via (Subtype.val (p := fun v => b v = true)) (Writes.input _))
        (fun w => (e _).mp w.property)
      obtain ⟨out,time,good⟩ := pol
      refine ⟨_,time,?_⟩
      intro w
      obtain ⟨f,eq,g⟩ := good w
      exact ⟨f,eq,fun a => ⟨(g a).2,fun _ => (g a).1⟩⟩
  unfold family at branches
  choose bits time spec using branches
  let out := fun w => bits (b w) ⟨w,rfl⟩
  have emits : Writes letters out := by
    apply Fast.casesOf (value := b) (name := fun c => [c]) (by intro a b; simp) t
    intro a
    apply (time a).congr
    rintro ⟨u,rfl⟩
    rfl
  have good (w : Word) : ∃ f : Fold w, output f = out w ∧
      ∀ g : Fold w, Large w f.score g.score := spec (b w) ⟨w,rfl⟩
  choose f eq bound using good
  exact ⟨f,Fast.poly (b := id) (f := fun w => output (f w)) ()
    (emits.congr fun w => (eq w).symm),bound⟩

end Policy
end Ratio
