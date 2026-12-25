module

public import CubicHP.MenuTime

/-! Reflection for descending single branches. The exterior is reflected
across x+y=1. The starting ray and the far endpoint must stay fixed. -/
@[expose] public section
namespace CubicHP.Ratio
open Weave
noncomputable section

namespace Single

def reflect (p : Site) : Site := (1-Y p,1-X p,Z p)

def mirror (b : Bool) (p : Site) : Site :=
  if b ∧ X p+2 ≤ Y p then reflect p else p

def Support (p : Site) := X p = Y p ∨ (X p = 0 ∧ Y p = 1) ∨ X p+2 ≤ Y p

theorem mirror_inj (b : Bool) : Function.Injective (mirror b) := by
  rintro ⟨x,y,z⟩ ⟨u,v,w⟩
  cases b
  · exact fun e => e
  simp only [mirror,true_and,reflect,X,Y,Z]
  split_ifs <;> simp only [Prod.mk.injEq] <;> omega

variable {p q : Site} {f : Line} {d r : ℕ} {H : ℕ → Prop}

theorem reflect_adj (h : Adj p q) : Adj (reflect p) (reflect q) := by
  rcases p with ⟨x,y,z⟩
  rcases q with ⟨u,v,w⟩
  have a := (show ∀ d ∈ dirs, (-d.2.1,-d.1,d.2.2) ∈ dirs by decide) _ h
  have e : reflect (u,v,w) - reflect (x,y,z) = (-(v-y),-(u-x),w-z) := by
    simp [reflect,X,Y,Z,Prod.mk_sub_mk]
  unfold Adj
  rw [e]
  exact a

theorem fixed (e : X p + 2 ≤ Y p) (u : Support q) (v : ¬ X q+2 ≤ Y q)
    (h : Adj p q) : reflect q = q := by
  rcases p with ⟨x,y,z⟩
  rcases q with ⟨a,b,c⟩
  simp [reflect,X,Y,Z,Support,Adj,dirs,Prod.mk_sub_mk] at *
  omega

theorem mirror_adj (b : Bool) (u : Support p) (v : Support q) (h : Adj p q) :
    Adj (mirror b p) (mirror b q) := by
  cases b with
  | false => exact h
  | true =>
    simp only [mirror,true_and]
    split_ifs with a c c
    · exact reflect_adj h
    · exact (fixed a v c h) ▸ reflect_adj h
    · exact (fixed c u a (adj_symm h)) ▸ reflect_adj h
    · exact h

theorem support (t : Template false false false d H r f) {j : ℕ} (l : j ≤ d) :
    Support (f j) := by
  rcases l.eq_or_lt with rfl|u
  · rw [t.last]; exact .inl rfl
  rcases t.inside j u with ⟨a,b|b,_⟩|x
  · exact .inl (a.trans b.symm)
  · exact .inr (.inl ⟨a,b⟩)
  exact .inr (.inr x.deep)

theorem region (b : Bool) (e : Home p ∨ Outside false false false p) :
    Home (mirror b p) ∨ Outside b false false (mirror b p) := by
  rcases e with a|a
  · have h : ¬ (b = true ∧ X p+2 ≤ Y p) := by
      obtain ⟨x,y,_⟩ := a
      omega
    rw [mirror,ite_eq_right h]
    exact .inl a
  cases b
  · exact .inr a
  rw [mirror,ite_eq_left ⟨rfl,a.deep⟩]
  obtain ⟨k,l,m,u,v,z⟩ := a
  right
  constructor <;> simp [reflect,X,Y,Z,baseSum] at * <;> omega

theorem oriented (t : Template false false false d H r f) (b : Bool) :
    Template b false false d H r (fun j => mirror b (f j)) := by
  refine ⟨⟨?_,?_⟩,?_,?_,fun _ l => region b (t.inside _ l),?_⟩
  · intro i u j v e
    exact t.simple i u j v (mirror_inj b e)
  · intro i u
    exact mirror_adj b (support t u.le) (support t u) (t.step _ u)
  · rw [t.first]; cases b <;> rfl
  · rw [t.last]; cases b <;> rfl
  obtain ⟨E,k,w⟩ := t.wins
  refine ⟨E,k,fun x h => ?_⟩
  obtain ⟨v,g,p,q,e⟩ := w x h
  exact ⟨v,g,p,q,mirror_adj b (support t (by omega)) (support t v) e⟩

end Single

namespace Cost
open CubicHP.Machine.Stack

theorem Location.mirror {U : Type} {x : U → Bits} {b : U → Bool} {p : U → Site}
    (q : Location x p) (t : Test x (fun v => b v)) :
    Location x (fun v => Single.mirror (b v) (p v)) := by
  have one := Signed.const x 1
  exact (t.and ((q.first.add (.const _ 2)).le q.second)).loc
    (.xyz (one.sub q.second) (one.sub q.first) q.third) q

end Cost
end
end CubicHP.Ratio
