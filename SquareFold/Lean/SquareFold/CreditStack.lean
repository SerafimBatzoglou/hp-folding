module

public import SquareFold.Payment

/-! A compositional accounting rule. Claims have ordered times relative
to the opening index. Never charge the opening rung in a layer. -/
@[expose] public section
namespace SquareFold.Rung.Layer
open SquareHP

variable {d e h x d' e' h' x' : ℤ} {F I G J H K : Prop}
variable (p : Layer d e h x F I G J) (q : Layer d' e' h' x' G J H K)
variable {n R t : ℤ} {M : ℤ → Prop}

/-- R is the distance from the first to the second opening site,
traversed through the as yet unfilled arc. -/
def onArms (d e R t : ℤ) : Prop := 0 ≤ t ∧ t ≤ R ∧ (t ≤ d ∨ R-e ≤ t)

def place (R t : ℤ) := if t ≤ d then p.left.path t else p.rightPath (R-t)

theorem left_place (R : ℤ) (l : t ≤ d) :
    p.place R t = p.left.path t := ite_eq_left l

theorem right_place (room : d+e < R) (u : R-e ≤ t) :
    p.place R t = p.rightPath (R-t) := ite_eq_right (by omega)

theorem closed_place {a c : ℤ} (hc : 0 < c) (onA : onArms d e (d+c+e) t) :
    p.closedPath a c t = p.place (d+c+e) t := by
  obtain ⟨l,r,u|u⟩ := onA
  · rw [p.left_place _ u,p.left_preserved a hc u]
  rw [p.right_place (by omega) u]
  have eq := p.right_preserved a hc (i := d+c+e-t) (by omega) (by omega)
  rwa [show d+c+e-(d+c+e-t)=t by omega] at eq

theorem lower_place (room : d+d'+(e+e') < R) (onA : onArms d e R t) :
    (p.stack q).place R t = p.place R t := by
  have pd := q.left.span
  have pe := q.right.span
  obtain ⟨_,r,u|u⟩ := onA
  · rw [p.left_place R u,(p.stack q).left_place _ (by omega)]
    exact p.left.below q.left u
  rw [p.right_place (by omega) u,(p.stack q).right_place room (by omega)]
  unfold rightPath stack
  simp only [Lane.rename_path]
  exact congrArg reflect (p.right.below q.right (i := R-t) (by omega))

theorem upper_place (room : d+d'+(e+e') < R) (onA : onArms d' e' (R-d-e) t) :
    (p.stack q).place R (d+t) = offset x h (q.place (R-d-e) t) := by
  obtain ⟨l,r,u|u⟩ := onA
  · rw [q.left_place _ u,(p.stack q).left_place _ (by omega)]
    change p.left.joinPath q.left (d+t) = _
    rw [p.left.above q.left (by omega),show d+t-d=t by omega]
  rw [q.right_place (by omega) u,(p.stack q).right_place room (by omega)]
  unfold rightPath stack
  simp only [Lane.rename_path,Lane.stack]
  rw [p.right.above q.right (by omega),show R-(d+t)-e=R-d-e-t by omega]
  apply Prod.ext <;> simp only [reflect,offset]
  omega

structure Earn (n R : ℤ) (M : ℤ → Prop) (z : ℤ × ℤ) : Prop where
  fst : onArms d e R z.1
  snd : onArms d e R z.2
  new : 0 < z.1 ∨ z.2 < R
  h₁ : M z.1
  h₂ : M z.2
  inner : z.1+1 < z.2
  outer : z.2+1 < z.1+n
  adj : Adj (p.place R z.1) (p.place R z.2)

def Pays (n R : ℤ) (M : ℤ → Prop) (k : ℕ) :=
  ∃ S : Finset (ℤ × ℤ), k ≤ S.card ∧ ∀ z ∈ S, p.Earn n R M z

theorem lower_earn (room : d+d'+(e+e') < R) {z : ℤ × ℤ} (a : p.Earn n R M z) :
    (p.stack q).Earn n R M z := by
  have pd := q.left.span
  have pe := q.right.span
  have grow (t : ℤ) (ht : onArms d e R t) : onArms (d+d') (e+e') R t := by
    unfold onArms at *
    omega
  refine ⟨grow _ a.fst,grow _ a.snd,a.new,a.h₁,a.h₂,a.inner,a.outer,?_⟩
  rw [p.lower_place q room a.fst,p.lower_place q room a.snd]
  exact a.adj

def advance (d : ℤ) (z : ℤ × ℤ) := (d+z.1,d+z.2)

theorem advance_inj (d : ℤ) : Function.Injective (advance d) := by
  intro u v e
  simp only [advance,Prod.mk.injEq] at e
  exact Prod.ext (by omega) (by omega)

theorem upper_earn (room : d+d'+(e+e') < R) {z : ℤ × ℤ}
    (a : q.Earn n (R-d-e) (fun i => M (d+i)) z) :
    (p.stack q).Earn n R M (advance d z) := by
  have pd := p.left.span
  have pe := p.right.span
  have grow (t : ℤ) (ht : onArms d' e' (R-d-e) t) :
      onArms (d+d') (e+e') R (d+t) := by unfold onArms at *; omega
  refine ⟨grow _ a.fst,grow _ a.snd,?_,a.h₁,a.h₂,?_,?_,?_⟩
  · have := a.fst.1
    left
    exact add_pos_of_pos_of_nonneg pd this
  · have := a.inner
    simp only [advance]
    omega
  · have := a.outer
    simp only [advance]
    omega
  · simp only [advance,p.upper_place q room a.fst,p.upper_place q room a.snd]
    exact offset_adj _ _ a.adj

theorem no_repeat {z y : ℤ × ℤ} (a : p.Earn n R M z)
    (b : q.Earn n (R-d-e) (fun i => M (d+i)) y) : advance d y ≠ z := by
  rintro rfl
  have l := a.fst.2.2
  have r := a.snd.2.2
  simp only [advance] at l r
  have h₁ := b.fst.1
  have h₂ := b.snd.2.1
  have h₃ := b.inner
  have h₄ := b.new
  omega

theorem pays_stack {k l : ℕ} (room : d+d'+(e+e') < R) (a : p.Pays n R M k)
    (b : q.Pays n (R-d-e) (fun i => M (d+i)) l) : (p.stack q).Pays n R M (k+l) := by
  obtain ⟨s,hs,ps⟩ := a
  obtain ⟨t,ht,pt⟩ := b
  have dis : Disjoint s (t.image (advance d)) := by
    apply Finset.disjoint_left.mpr
    intro z hz h
    obtain ⟨y,hy,eq⟩ := Finset.mem_image.mp h
    exact p.no_repeat q (ps _ hz) (pt _ hy) eq
  refine ⟨s ∪ t.image (advance d),?_,?_⟩
  · rw [Finset.card_union_of_disjoint dis,Finset.card_image_of_injective _ (advance_inj d)]
    omega
  intro z hz
  rcases Finset.mem_union.mp hz with u|u
  · exact p.lower_earn q room (ps z u)
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp u
  exact p.upper_earn q room (pt y hy)

end SquareFold.Rung.Layer
