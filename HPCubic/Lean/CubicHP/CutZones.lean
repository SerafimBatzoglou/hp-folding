module

public import CubicHP.CutSplice

/-! Lower connections for the circular construction go down in z.
The second connection uses the negative x direction for its slack. -/
@[expose] public section
namespace CubicHP.Ratio.Slide
open Weave

def swivel (o : Bool) (p : Site) : Site :=
  if o then (Y p,Z p,X p) else (Z p+1,Y p,X p)

def connector (o : Bool) (d i : ℕ) := swivel o (link 0 d i)

def Foot (o : Bool) (p : Site) :=
  if o then X p < 0 ∧ Y p = 0 else X p = 1 ∧ Y p < 0

structure Zone (n : ℕ) (o b : Bool) (p : Site) : Prop where
  clear : ¬Upper (2*n) p
  avoid : ∀ a, ¬Foot a p
  layer : 1 ≤ Z p ↔ b = true
  side : Y p < X p ↔ (o ^^ b) = true

def Bank (n : ℕ) (o : Bool) (p : Site) :=
  Zone n o false p ∨ Bend (2*n) o p ∨ Zone n o true p

variable {n i d : ℕ} {o b : Bool} {p q : Site}

theorem swivel_inj (o : Bool) : Function.Injective (swivel o) := by
  rintro ⟨x,y,z⟩ ⟨u,v,w⟩
  cases o <;> simp [swivel,X,Y,Z] <;> omega

theorem swivel_adj (o : Bool) (h : Adj p q) : Adj (swivel o p) (swivel o q) := by
  let perm := fun v => if o then (Y v,Z v,X v) else (Z v,Y v,X v)
  have m : ∀ v ∈ dirs, perm v ∈ dirs := by unfold perm; cases o <;> decide
  have e : swivel o q - swivel o p = perm (q-p) := by
    cases o <;> simp [swivel,perm,X,Y,Z,Prod.mk_sub_mk]
  unfold Adj
  rw [e]
  exact m _ h

theorem connector_run (o : Bool) (h : d%2 = 1) : Weave.Run (connector o d) d := by
  have r := link_run 0 h
  exact ⟨fun i hi j hj e => r.simple i hi j hj (swivel_inj o e),
    fun i hi => swivel_adj o (r.step i hi)⟩

theorem connector_mem (o : Bool) (l : 0 < i) (u : i < d) : Foot o (connector o d i) := by
  obtain ⟨a,e⟩ := link_mem 0 l u
  cases o <;> simp [Foot,connector,swivel,Lower,X,Y,Z] at * <;> omega

theorem connector_first (o : Bool) (m : 2 ≤ n) (d : ℕ) :
    connector o d 0 = center n o (n-1) := by
  rw [center_last _ m,connector,link_first]
  cases o <;> rfl

theorem connector_last (o : Bool) (n : ℕ) (h : d%2 = 1) :
    connector o d d = center n (!o) 0 := by
  rw [center_first,connector,link_last 0 h]
  cases o <;> rfl

theorem Zone.unique {a e : Bool} (l : Zone n o b p) (r : Zone n a e p) :
    o = a ∧ b = e := by
  have x := l.layer.symm.trans r.layer
  have y := l.side.symm.trans r.side
  cases o <;> cases b <;> cases a <;> cases e <;> simp_all only [Bool.false_eq_true,
    Bool.xor_false,Bool.xor_true,Bool.not_true,Bool.not_false,iff_false,iff_true,
    not_true_eq_false,and_self]

theorem Bank.avoid (v : Bank n o p) (a : Bool) : ¬Foot a p := by
  rcases v with h|h|h
  · exact h.avoid a
  · have u := h.1
    cases a <;> simp [Foot,Upper] at * <;> omega
  · exact h.avoid a

theorem Bank.disjoint (p : Site) (l : Bank n false p) (r : Bank n true p) : False := by
  rcases l with h|h|h <;> rcases r with k|k|k
  · exact Bool.false_ne_true (h.unique k).1
  · exact h.clear k.1
  · exact Bool.false_ne_true (h.unique k).1
  · exact k.clear h.1
  · exact Bool.false_ne_true (h.2.mp (k.2.mpr rfl))
  · exact k.clear h.1
  · exact Bool.false_ne_true (h.unique k).1
  · exact h.clear k.1
  · exact Bool.false_ne_true (h.unique k).1

theorem Foot.disjoint (p : Site) (l : Foot false p) (r : Foot true p) : False := by
  simp [Foot] at *
  omega

end CubicHP.Ratio.Slide
