module

public import CubicHP.CutAssembly

/-! A single canonical track runs along the diagonal at z=0, drawing
below it. Reverse by reflecting in the perpendicular diagonal and
reading the drawing backwards, then apply the usual lattice placement. -/
@[expose] public section
namespace CubicHP.Ratio.Slide
open Weave

structure Clear (n : ℕ) (p : Site) : Prop where
  side : X p ≤ Y p
  depth : Z p ≤ 0
  low : 0 < Y p ∨ (X p = 0 ∧ Y p = 0)
  high : X p < (↑(n-1 : ℕ) : ℤ) ∨ (X p = ↑(n-1 : ℕ) ∧ Y p = ↑(n-1 : ℕ))

def mirror (n : ℕ) (p : Site) : Site :=
  ((↑(n-1 : ℕ) : ℤ) - Y p,(↑(n-1 : ℕ) : ℤ) - X p,Z p)

def reflected (n d : ℕ) (f : Line) : Line := fun i => mirror n (f (d-i))

variable {n d k i : ℕ} {p q : Site} {f : Line} {H : ℕ → Prop}

theorem mirror_twice (n : ℕ) (p : Site) : mirror n (mirror n p) = p := by
  simp [mirror,X,Y,Z]

theorem mirror_adj (n : ℕ) (h : Adj p q) : Adj (mirror n p) (mirror n q) := by
  have m : ∀ v ∈ dirs, (-Y v,-X v,Z v) ∈ dirs := by decide
  have e : mirror n q - mirror n p = (-Y (q-p),-X (q-p),Z (q-p)) := by
    simp [mirror,X,Y,Z,Prod.mk_sub_mk]
  unfold Adj
  rw [e]
  exact m _ h

theorem Clear.mirrored (h : Clear n p) : Clear n (mirror n p) := by
  obtain ⟨a,b,c,e⟩ := h
  constructor <;> simp [mirror,X,Y,Z] at * <;> omega

theorem reflected_run (n : ℕ) (h : Weave.Run f d) : Weave.Run (reflected n d f) d := by
  constructor
  · intro i hi j hj e
    have m := congrArg (mirror n) e
    simp only [reflected,mirror_twice] at m
    have := h.simple _ (by omega) _ (by omega) m
    omega
  intro j hj
  apply mirror_adj
  apply adj_symm
  have r := h.step (d-(j+1)) (by omega)
  rwa [show d-(j+1)+1 = d-j by omega] at r

theorem reflected_wins (n : ℕ) (h : Wins f d (fun i => H (d-i)) k) :
    Wins (reflected n d f) d H k := by
  obtain ⟨E,s,u⟩ := h
  let turnEdge : Weave.Edge → Weave.Edge := fun x => (d-x.2,d-x.1)
  have inj : Set.InjOn turnEdge ↑E := by
    intro x hx y hy e
    obtain ⟨l,m,_⟩ := u x hx
    obtain ⟨a,b,_⟩ := u y hy
    simp only [turnEdge,Prod.mk.injEq] at e
    exact Prod.ext (by omega) (by omega)
  refine ⟨E.image turnEdge,by rwa [Finset.card_image_iff.mpr inj],?_⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨l,m,a,b,e⟩ := u y hy
  dsimp only [turnEdge]
  refine ⟨by omega,by omega,b,a,?_⟩
  rw [reflected,reflected,Nat.sub_sub_self l,Nat.sub_sub_self (by omega)]
  exact mirror_adj _ (adj_symm e)

namespace Scene

theorem clear_place {c : Scene} (m : 0 < c.n) (o b : Bool) (h : Clear c.n p) :
    Zone c.n o b (place (2*c.n) o (c.base b) p) := by
  have l : top (2*c.n) = c.n-1 := by unfold top; omega
  have r : ¬c.n ≤ c.n-1 := by omega
  obtain ⟨s,v,a,z⟩ := h
  cases o <;> cases b <;> constructor
    <;> (try intro (j : Bool); cases j)
    <;> simp [place,exchange,orient,Weave.row,Weave.flip,base,l,r,Upper,Foot,X,Y,Z] at * <;> omega

theorem diagonal_place {c : Scene} (o b : Bool) (m : i < c.n) :
    place (2*c.n) o (c.base b) (i,i,0) = center (2*c.n) o (c.base b+i) := by
  have l : top (2*c.n) = c.n-1 := by unfold top; omega
  have r : ¬c.n ≤ c.n-1 := by omega
  have u : ¬c.n+i ≤ c.n-1 := by omega
  cases b <;> unfold place center <;> congr 1 <;>
    simp [orient,Weave.row,Weave.flip,base,l,r,u,show i ≤ c.n-1 by omega,X,Y,Z]
  omega

end Scene
end CubicHP.Ratio.Slide
