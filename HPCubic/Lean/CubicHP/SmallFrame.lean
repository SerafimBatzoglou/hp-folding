module

public import CubicHP.MarkerFrame

/-! Exact primary widths on the selected short-piece plan. The loan
can only be an ordinary reserve with no direct credit. -/
@[expose] public section
namespace CubicHP.Ratio.LocalPlan
open Arm Suffix
noncomputable section

def Action.widths : Action → List ℕ
  | .ordinary => [1]
  | .branch k q _ => if k = .spare then [1,1,q+1] else [1,q+1]

def widths : Plan → List ℕ
  | [] => []
  | x::xs => x.widths ++ widths xs

variable {p : ℕ → Prop} {t : ℕ → ℕ} {N i n b s j q d h m : ℕ}
  {k : Kind} {x : Action} {xs : Plan}

namespace Small
variable (g : Small p i n b) (u : n ≤ N) (v : b ≤ tally p i)
include g u v

theorem raw_eq (a : b ≤ j) (e : j < sites p i n+b) :
    primaryAt p N (tally p i-b+j) = slot p i n b j := by
  obtain ⟨_,l,f,z⟩ := g.valid e
  rw [primaryAt,show tally p i-b+j = tally p (slot p i n b j) by omega]
  exact tally.locate_tally (l.trans_le u) f

theorem raw_le (a : b ≤ j) (e : j ≤ sites p i n+b) :
    slot p i n b j ≤ primaryAt p N (tally p i-b+j) := by
  rcases e.eq_or_lt with rfl|l
  · rw [g.last le_rfl]
    have := delta (p := p) g.piece.lt.le
    exact pos_lower u (by omega)
  exact (g.raw_eq u v a l).ge

theorem plain (a : j < sites p i n+b) (t : ℕ → ℕ) :
    Backed p t N (tally p i-b+j) (tally p i-b+j+1) (plainTag (row p t i n b) j) := by
  refine ⟨rfl,fun e => ?_⟩
  have sign := (g.exact_sign t a).mp (of_decide_eq_true e)
  dsimp only [LocalPlan.sign] at sign
  have l : b ≤ j := by
    by_contra! z
    rw [g.at_zero z.le,g.at_zero z] at sign
    omega
  have r : j+1 < sites p i n+b := by
    by_contra! z
    rw [g.last z] at sign
    omega
  unfold Direct
  rw [g.raw_eq u v l a,Nat.add_assoc,g.raw_eq u v (by omega) r]
  exact ⟨sign.1.trans_le u,sign.2⟩

theorem double (a : b ≤ j) (l : j+1+q ≤ sites p i n+b) (z : h+2 ≤ q)
    (w : (row p t i n b).mass (j+(h+2)) + (h+4) ≤ (row p t i n b).mass (j+1+q)) :
    Supply p N (tally p i-b+j) (tally p i-b+j+(q+1)) h := by
  have x := g.position t (k := j+(h+2)) (by omega) (by omega)
  have y := g.position t (k := j+1+q) (by omega) l
  have r := g.raw_eq u v (j := j+(h+2)) (by omega) (by omega)
  have f := g.raw_le u v (by omega) l
  refine ⟨by omega,?_⟩
  rw [show tally p i-b+j+h+2 = tally p i-b+(j+(h+2)) by omega,
      show tally p i-b+j+(q+1) = tally p i-b+(j+1+q) by omega,r]
  omega

theorem branch (a : b ≤ j) (l : j+1+q ≤ sites p i n+b)
    (e : 0 < h) (f : h ≤ q) (y : 0 < (row p t i n b).y (j+q))
    (w : k.fits (row p t i n b) j d q h) :
    Backed p t N (tally p i-b+j) (tally p i-b+j+(q+1)) (k.tag h) := by
  by_cases z : k = .taper ∨ k = .spare
  · rcases z with rfl|rfl <;> exact g.double u v a l w.2.1 w.2.2
  have eq : k.tag h = .single (k.gross h / 2) := by cases k <;> simp_all [Kind.tag]
  rw [eq]
  exact ⟨i,n,b,j,d,q,h,k,g,u,v,a,l,rfl,by omega,e,f,y,w,eq⟩

theorem head_frame (a : x.Legal (row p t i n b) j s) (l : j+x.width ≤ sites p i n+b) :
    Frame p t N (tally p i-b+j) (tally p i-b+(j+x.width)) (x.tags (row p t i n b) j)
      x.widths := by
  cases x with
  | ordinary =>
    rw [Action.width,← Nat.add_assoc]
    exact .cons (by decide) (g.plain u v l t) (.nil _)
  | branch k q h =>
    have loan := g.loan_le
    simp only [Action.Legal,Action.width] at a l ⊢
    obtain ⟨e,f,y,_,w⟩ := a
    by_cases z : k = .spare
    · subst k
      simp only [Kind.kept,show 3-1=2 by decide] at l w y ⊢
      have r := g.branch u v (by omega) (by omega) e f y w
      rw [show tally p i-b+(j+2) = tally p i-b+j+1+1 by omega] at r
      rw [show tally p i-b+(j+(3+q)) = tally p i-b+j+1+1+(q+1) by omega]
      have b1 := g.plain u v (j := j+1) (by omega) t
      rw [← Nat.add_assoc] at b1
      exact .cons (by decide) (g.plain u v (by omega) t)
        (.cons (by decide) b1 (.cons (by omega) r (.nil _)))
    have eq := (k.one_reserve h z).2
    simp only [eq,show 2-1=1 by decide,Action.tags,Action.widths,ite_eq_right z] at l w y ⊢
    have r := g.branch u v (by omega) (by omega) e f y w
    rw [← Nat.add_assoc] at r
    rw [show tally p i-b+(j+(2+q)) = tally p i-b+j+1+(q+1) by omega]
    exact .cons (by decide) (g.plain u v (by omega) t) (.cons (by omega) r (.nil _))

theorem all_frame (a : Allowed (row p t i n b) j s m xs) (l : j+m ≤ sites p i n+b) :
    Frame p t N (tally p i-b+j) (tally p i-b+(j+m)) (tags (row p t i n b) j xs)
      (widths xs) := by
  induction xs generalizing j s m with
  | nil =>
    have z : m = 0 := a
    subst m
    exact .nil _
  | cons x xs ih =>
    obtain ⟨legal,y,rest⟩ := a
    have left := g.head_frame u v legal (by omega)
    have right := ih rest (by omega)
    rw [show j+x.width+(m-x.width) = j+m by omega] at right
    exact left.append right

theorem chosen_frame (s : Fin 4) (t : ℕ → ℕ) :
    let r := row p t i n b
    Frame p t N (tally p i-b) (tally p n) (tags r 0 (select (r,s))) (widths (select (r,s))) := by
  let r := row p t i n b
  have h : Allowed r 0 s.val r.len (select (r,s)) := selected (r,s)
  have eq : r.len = sites p i n+b := g.len t
  have := delta (p := p) g.piece.lt.le
  have z := g.all_frame u v h (by omega)
  rw [show tally p i-b+(0+r.len) = tally p n by omega] at z
  exact z

end Small
end
end CubicHP.Ratio.LocalPlan
