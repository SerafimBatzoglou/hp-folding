module

public import HP3D.SwapPolicy

/-! Partition new stock into old resources, the traded exterior column and the center that became the single's new home. -/
@[expose] public section
namespace HP3D.Lower.Patch
open Grid FccHP Finset
open scoped Classical
noncomputable section

open Slide Mode Tier
namespace Swap
variable {s : Slide} {a : Gaps} {r k l i j : ℕ} {x u : ℤ} {t : Tier} {q : Token}

variable {h : r+s.len ≤ a.length} {f : Flags} (v : Permits h f)

def carry (h : r+s.len ≤ a.length) (f : Flags) (k i : ℕ) (q : Token) :=
  claim h k i q ∧ (accept s f k i → q ≠ (pathAt s k i,Tier.base))
def intake (s : Slide) (f : Flags) (k i : ℕ) (q : Token) :=
  f k i ∧ q.1 = pathAt s k i+(0,1) ∧ q.2 ≠ center
def plug (s : Slide) (f : Flags) (k i : ℕ) (q : Token) :=
  accept s f k i ∧ q = (pathAt s k i+(0,-1),center)

theorem resources (h : r+s.len ≤ a.length) (k i : ℕ) :
    (Job.two (kind h k i)).stock ⊆
      (Job.two .skip).stock ++ full (0,1) ++ full (extra h k i) := by
  unfold kind extra
  split <;> decide

include v

theorem classify (hk : k ≤ s.last) (d : i ≤ s.size k)
    (w : (chart h f k i).has (pathAt s k i) q) :
    carry h f k i q ∨ intake s f k i q ∨ plug s f k i q := by
  by_cases p : accept s f k i
  · rw [receives v p] at w
    obtain ⟨t,g,rfl⟩ := w
    simp [Job.stock,Solo.uses] at g
    rcases g with rfl|rfl
    · left
      refine ⟨original h hk d ?_,by simp [offset]⟩
      rw [take v p]
      exact ⟨_,by simp [Job.stock],rfl⟩
    exact .inr (.inr ⟨p,rfl⟩)
  by_cases e : f k i
  · rw [chart,ite_eq_left e] at w
    obtain ⟨t,g,rfl⟩ := w
    have b := resources h k i g
    simp only [List.mem_append] at b
    rcases b with (m|m)|m
    · refine .inl ⟨original h hk d ?_,fun a => (p a).elim⟩
      rw [send v e]
      exact ⟨_,m,rfl⟩
    · simp [full] at m
      rcases m with rfl|rfl <;> exact .inr (.inl ⟨e,rfl,by simp [offset]⟩)
    simp [full] at m
    rcases m with rfl|rfl <;>
      exact .inl ⟨(v _ _ e).spare _ (by simp),fun a => (p a).elim⟩
  rw [chart,ite_eq_right e,ite_eq_right p] at w
  exact .inl ⟨original h hk d w,fun a => (p a).elim⟩

theorem no_plug (c : color k = color l) (a : plug s f k i q) (b : carry h f l j q) :
    False := by
  obtain ⟨⟨m,n,d,u,p⟩,rfl⟩ := a
  rw [← p,add_assoc,show ((0,1):Pos)+(0,-1) = 0 by decide,add_zero] at b
  have w := v m n d
  obtain ⟨e,g⟩ := clear h (u.trans c) w.pair b.1
  exact w.empty l j (u.trans c) e g

theorem no_intake (hl : l ≤ s.last) (c : color k = color l) (dj : j ≤ s.size l)
    (a : intake s f k i q) (b : carry h f l j q) : False := by
  obtain ⟨d,e,g⟩ := a
  have w := v k i d
  obtain ⟨n,t,y,⟨u,p⟩,r⟩ := w.single
  obtain ⟨q,z⟩ := q
  change q = _ at e
  subst q
  rw [p] at b
  cases z with
  | center => exact g rfl
  | top =>
    have l' : n < (Endcap.row h (target k)).n := by
      change n < ((Endcap.board h).rows (target k)).n
      rwa [(Endcap.board h).size h y]
    exact no_top h u w.pair w.upright l' r p c b.1
  | base =>
    have z : claim h (target k) n (pathAt s (target k) n,Tier.base) := by
      apply original h y t.le
      rw [unchanged h (by decide) r]
      exact ⟨(0,Tier.base),by simp [Job.stock,Solo.uses],by simp [offset]⟩
    obtain ⟨g,rfl⟩ := unique h hl y (c.symm.trans u) dj t.le b.1 z
    subst l
    exact b.2 ⟨k,i,d,u,p⟩ rfl

end Swap
end
end HP3D.Lower.Patch
