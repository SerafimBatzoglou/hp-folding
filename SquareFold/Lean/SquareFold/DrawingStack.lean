module

public import SquareFold.DrawingLoop

/-! Compile a sequence of physical moves to a fold, with room for
forgetting unused rays and dropping surplus contacts. -/
@[expose] public section
namespace SquareFold.Drawing
open SquareHP Rung

variable {f g k l : ℕ} {d e h x n a R : ℤ} {F I G J : Prop} {M : ℤ → Prop}

theorem horizontal_pays (u : flat f) (v : flat g) (p : Layer d e h x F I G J)
    (fi : F → west f) (ii : I → east f) (go : west g → G) (jo : east g → J)
    (good : p.Pays n R M k) : (horizontal u v p fi ii go jo).Pays R M k := by
  obtain ⟨S,c,b⟩ := good
  refine ⟨S,c,fun z hz => ?_⟩
  have q := b _ hz
  exact ⟨q.fst,q.snd,q.fst.1,q.snd.2.1,q.inner,q.new,q.h₁,q.h₂,q.adj⟩

inductive Stack : ℕ → ℤ → (ℤ → Prop) → ℕ → Type where
  | stop {f : ℕ} {R : ℤ} {M : ℤ → Prop} (hr : 0 < R) (odd : R%2=1) : Stack f R M 0
  | move {f g k l : ℕ} {d e R : ℤ} {M : ℤ → Prop} (t : Tile f g d e) (room : d+e < R) (ok : t.Pays R M k)
      (tail : Stack g (R-d-e) (fun i => M (d+i)) l) : Stack f R M (k+l)
  | forget {f g k l : ℕ} {R : ℤ} {M : ℤ → Prop} (bits : f=g ∨ (f<4 ∧ f &&& g = g)) (budget : k ≤ l)
      (tail : Stack g R M l) : Stack f R M k

namespace Stack

def compile {f : ℕ} {R : ℤ} {M : ℤ → Prop} {k : ℕ} : Stack f R M k → Fill f R
  | .stop hr odd => close _ hr odd
  | .move t _ _ tail => t.wrap tail.compile
  | .forget bits _ tail => tail.compile.weaken bits

theorem pays (s : Stack f R M k) : s.compile.Pays M k := by
  induction s with
  | stop => exact Fill.zero _ _
  | move t room ok _ ih => exact t.wrap_pays _ room ok ih
  | forget bits budget tail ih =>
    obtain ⟨S,c,b⟩ := ih
    exact ⟨S,budget.trans c,b⟩

theorem collect {w : Word} {u : ℤ} (t : Finset (Idx w))
    (s : Stack f R (Present t (R+a) u) k) (o : Opening f a)
    (ha : 0 < a) (hr : 0 < R) (len : (w.length:ℤ) ≤ R+a) (lo : 0 ≤ u) (hi : u < R+a)
    (outer : o.Pays R (Present t (R+a) u) l) :
    l+k ≤ paid ((o.loop s.compile ha hr).restrict w len lo hi) t :=
  o.collect s.compile t ha hr len lo hi outer s.pays

end Stack
end SquareFold.Drawing
