module

public import HP3D.TubePaint

/-! Attach the initial straight tails. Both wings are confined below the connector at every shared column. -/
@[expose] public section
namespace HP3D.Profile.Runs.Returns
open Finset Filter Topology
open scoped Classical


namespace Tube
open Grid Lower FccHP

def root (a : ℕ) (f : Bool) : Level := ⟨1+a,f⟩

def wing (x : ℤ) (u : Level) : Set Cell := {p |
  p 0=x ∧ -2 ≤ p 2 ∧ p 2 ≤ 0 ∧ 1 ≤ p 1 ∧ p 1 ≤ u.y}

def cage (x x' : ℤ) : Set Cell := {p |
  (p 0=x ∨ p 0=x') ∧ -2 ≤ p 2 ∧ p 2 ≤ 0 ∧ 1 ≤ p 1}

def Wing (τ : ℕ → Prop) (x : ℤ) (f : Bool) (u : Level) (n paid : ℕ) :=
  Painted τ (wing x u) (base x 1 f) (u.atX x) n (1+10*paid) paid

variable {x x' : ℤ} {a b n m k l : ℕ} {τ : ℕ → Prop} {u v : Level} {f g : Bool}

theorem stem (x : ℤ) (f : Bool) (a : ℕ) :
    Wire (shaft x 1 (railZ f) a) (base x 1 f) ((root a f).atX x) a 1 :=
  upright x 1 (railZ f) a

theorem build (x : ℤ) (f : Bool) {p : List Block} (h : Good p) (s : Supports τ a p) :
    Wing τ x f ((root a f).endAt p) (a+Lower.span (gaps p)) p.length := by
  have arm' := color s (arm x (root a f) h)
  have j := (blank τ (stem x f a)).append arm' (by
    rintro d ⟨l,m,_,b⟩ e
    exact Face.coords _ _ _ _ l (le_antisymm b e.2.2.2.1) m)
  apply j.mono _ le_rfl (by omega) (fun _ _ => id)
  rintro d (⟨l,m,r,t⟩|⟨l,m,r,t,w,_⟩)
  · refine ⟨l,?_,?_,r,t.trans (Level.up (root a f) h)⟩ <;> rw [m] <;> cases f <;> decide
  exact ⟨l,m,r,le_trans (by simp [root]) t,w⟩

theorem stub (x : ℤ) (f : Bool) (τ : ℕ → Prop) :
    Wing τ x f (root 0 f) 0 0 := by
  have e : (root 0 f).atX x = base x 1 f := by simp [root,Level.atX]
  unfold Wing
  rw [e]
  refine blank τ ⟨_,Trace.zero ?_,fun _ _ _ _ _ => by omega,(steps_any ..).mono (by decide)⟩
  cases f <;> simp [wing,root,base,railZ]

theorem Wing.high (a : Wing τ x f u n k) : 1 ≤ u.y := by
  obtain ⟨_,o,h,_⟩ := a
  have := h.inside n le_rfl
  exact this.2.2.2.1.trans this.2.2.2.2

theorem Wing.bound (d : beside x x') {p : Cell} (a : p ∈ wing x u)
    (b : p ∈ sky x x' u v) : p = u.atX x := by
  rcases b with b|b
  · exact b.2.2.2.2 (le_antisymm a.2.2.2.2 b.2.2.2.1)
  exact (d.ne (a.1.symm.trans b.1)).elim

theorem unite (d : beside x x') (left : Wing τ x f u a k)
    (right : Wing (fun i => τ (n-i)) x' g v b l) (len : n=a+m+b)
    (room : Room u v m ∨ Room v u m) :
    Painted τ (cage x x') (base x 1 f) (base x' 1 g) n (12+10*(k+l)) (k+l) := by
  have h := left.high
  have j := right.high
  have first := Painted.append left (blank _ (connector d room)) (fun _ => Wing.bound d)
  have both := first.append (Painted.flip right (by
    intro i e w
    exact (show n-i = a+m+(b-i) by omega) ▸ w)) (by
      rintro p (z|z) t
      · exact (d.ne (z.1.symm.trans t.1)).elim
      exact Wing.bound (Or.symm d) t (Or.symm z))
  rw [len]
  apply both.mono _ (by omega) (by omega) (fun _ _ => id)
  rintro p ((⟨e,b,c,g,_⟩|⟨e,b,c,g,_⟩|⟨e,b,c,g,_⟩)|⟨e,b,c,g,_⟩)
  · exact ⟨.inl e,b,c,g⟩
  · exact ⟨.inl e,b,c,h.trans g⟩
  · exact ⟨.inr e,b,c,j.trans g⟩
  exact ⟨.inr e,b,c,g⟩

end Tube

end HP3D.Profile.Runs.Returns
