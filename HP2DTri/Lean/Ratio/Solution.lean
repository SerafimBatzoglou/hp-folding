module
public import Ratio.Policy

/-! Assemble one uniform machine, including inputs without any H. -/
@[expose] public section
namespace Ratio.Cost
open Machine.Stack Letter

def Good (w : Word) (bits : Bits) :=
  ∃ f : Fold w, output f = bits ∧ ∀ g : Fold w, Guarantee f.score g.score

def Solution {U : Type} (x : U → Bits) (w : U → Word) :=
  ∃ out : U → Bits, Writes x out ∧ ∀ u, Good (w u) (out u)

theorem Solution.close (h : Solution letters id) : TwoThirds := by
  obtain ⟨out,time,ok⟩ := h
  unfold Good at ok
  choose f val spec using ok
  have emit : Writes letters (fun w => output (f w)) := time.congr fun w => (val w).symm
  exact ⟨f, Fast.poly (b := id) (f := fun w => output (f w)) () emit,spec⟩

variable {U A : Type} {x : U → Bits} {w : U → Word}

theorem Solution.cases [Fintype A] {f : U → A} {code : A → Bits}
    (inj : Function.Injective code)
    (read : Writes x (fun u => code (f u)))
    (h : ∀ a, Solution (fun u : {v // f v = a} => x u.val) (fun u => w u.val)) :
    Solution x w := by
  unfold Solution at h
  choose bits time spec using h
  refine ⟨fun u => bits (f u) ⟨u,rfl⟩, ?_, fun u => spec _ ⟨u,rfl⟩⟩
  apply Fast.casesOf (value := f) inj read
  intro a
  apply (time a).congr
  rintro ⟨u,rfl⟩
  rfl

theorem Solution.split {p : U → Prop} (test : Test x p)
    (yes : ∀ {V : Type} (g : V → U), (∀ v, p (g v)) →
      Solution (fun v => x (g v)) (fun v => w (g v)))
    (no : ∀ {V : Type} (g : V → U), (∀ v, ¬p (g v)) →
      Solution (fun v => x (g v)) (fun v => w (g v))) : Solution x w := by
  obtain ⟨b,t,e⟩ := test
  apply Solution.cases (f := b) (code := fun x => [x]) (by intro a b; simp) t
  rintro (_|_)
  · exact no Subtype.val fun v h => by have := (e v.val).mpr h; simp [v.property] at this
  · exact yes Subtype.val fun v => (e v.val).mp v.property

theorem Solution.of_walk {xs : U → List Site}
    (time : Emit x (fun u => delta (xs u)))
    (spec : ∀ u, ∃ h : Walk (w u) (xs u), ∀ g : Fold (w u),
      Guarantee h.fold.score g.score) : Solution x w := by
  refine ⟨_,time encode,?_⟩
  intro u
  obtain ⟨h,b⟩ := spec u
  exact ⟨h.fold,by rw [output,h.moves],b⟩

theorem Solution.polarOnly (h : Reads x w) (zero : ∀ u, (w u).count H = 0) :
    Solution x w := by
  have e : ∀ u, w u = polar (w u).length [] := by
    intro u
    have := zero u
    rcases parse (w u) with ⟨l,eq⟩|⟨l,ns,r,eq⟩
    · simp [eq]
    · simp [eq] at this
  let d : Site := (1,0)
  apply Solution.of_walk (xs := fun u => tailSites 0 d (w u).length)
  · apply (Emit.repeated h.len.pred d).congr
    intro u
    cases (w u).length with
    | zero => rfl
    | succ n => rw [tailSites,delta_tail]; rfl
  · intro u
    have h : Walk (w u) (tailSites 0 d (w u).length) := by
      conv => lhs; rw [e u]
      exact tail_walk (by decide +kernel) _ _
    exact ⟨h,fun g => by rw [g.small (by rw [zero];omega)]; unfold Guarantee; omega⟩

theorem Solution.allWords
    (positive : ∀ {V : Type} {y : V → Bits} {l r : V → ℕ} {s : V → List ℕ},
      Parsed y l s r → Solution y (fun v => spell (l v) (s v) (r v))) : TwoThirds := by
  have read : Reads letters id := Writes.input _
  apply Solution.close
  apply Solution.split (read.count.eq (.lit _ 0))
  · intro V g zero
    exact Solution.polarOnly (read.via g (Writes.input _)) zero
  · intro V g pos
    have e : ∀ v, ∃ l ns r, g v = spell l ns r := by
      intro v
      rcases parse (g v) with ⟨l,eq⟩|p
      · exact (pos v (by simp [eq])).elim
      · exact p
    choose l s r eq using e
    have src : Reads (fun v => letters (g v)) (fun v => spell (l v) (s v) (r v)) := by
      apply (Writes.input _).congr
      intro v
      rw [eq v]
    have sol := positive src.parseTime
    change Solution _ g
    conv => arg 2; rw [funext eq]
    exact sol

end Ratio.Cost
