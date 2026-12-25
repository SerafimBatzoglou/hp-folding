module

public import HP3D.Bare

/-! Exchange the ordinary single-partner job for the vacancy
patch at any set of compatible sites. -/
@[expose] public section
namespace HP3D.Lower.Patch
open Grid FccHP Finset
open scoped Classical
noncomputable section

open Job Tier Slide

def alter (f : ℕ → Prop) (b : Jobs) : Jobs := fun i =>
  if f i then .two .vacate else b i

theorem alter_plan {a : Gaps} {b : Jobs} {f : ℕ → Prop} (p : Plan a b)
    (u : ∀ i, f i → b i = .two .save) : Plan a (alter f b) := by
  have z (i) : alter f b i = .off ↔ b i = .off := by
    unfold alter; split
    next h => simp [u _ h]
    rfl
  refine ⟨mt (z _).mp p.first,?_,?_⟩
  · have h : ¬f a.length := fun e => by have := u _ e; rw [p.last] at this; contradiction
    simp [alter,h,p.last]
  intro i l d
  rcases p.progress _ l (mt (z _).mpr d) with ⟨j,e,g,m⟩|⟨j,e,r,g,m,v⟩
  · have q : ¬f i := fun h => by have := u _ h; rw [e] at this; contradiction
    exact .inl ⟨_,by rw [alter,ite_eq_right q,e],g,mt (z _).mp m⟩
  right
  by_cases q : f i
  · have b := Job.two.inj (e.symm.trans (u i q))
    subst j
    exact ⟨.vacate,ite_eq_left q,r,g,(z _).mpr m,mt (z _).mp v⟩
  exact ⟨j,by rw [alter,ite_eq_right q,e],r,g,(z _).mpr m,mt (z _).mp v⟩

abbrev Flags := ℕ → ℕ → Prop

namespace Board

variable {s : Slide} {a : Gaps} {r : ℕ} (b : Board s a r)

structure Vacancies (f : Flags) : Prop where
  source : ∀ k i, f k i → (b.rows k).job i = .two .save
  inside : ∀ k i, f k i → s.band ((s.frame k).port i) ∧ s.active k
  destination : ∀ k i, f k i → ∃ j : ℕ,
    (s.frame (target k)).port j = (s.frame k).port i ∧
    (b.rows (target k)).job j = .two .skip

def updated (f : Flags) : Chart := fun k => alter (f k) (b.rows k).job

def destTok (s : Slide) (k i : ℕ) : Token := (pathAt s k i+(0,1),center)

variable {b} {f : Flags} {k l i j : ℕ}
theorem inject_dest (e : color k = color l) (d : destTok s k i = destTok s l j) :
    k = l ∧ i = j := by
  have u := add_right_cancel (show pathAt s k i+(0,1) = pathAt s l j+(0,1)
    from congrArg Prod.fst d)
  have a := parallel_rows e (show axis (color k) (level k) = axis (color l) (level l)
    from congrArg Prod.snd u)
  subst l
  rw [linear_at (path_linear s _) i,linear_at (path_linear s _) j] at u
  have v : (i:ℤ) = j := congrArg Prod.fst (add_left_cancel u)
  exact ⟨rfl,by omega⟩

namespace Vacancies
variable (v : b.Vacancies f)
include v

theorem empty (u : f k i) (e : color k = color l) :
    ¬((b.rows l).job j).has (pathAt s l j) (destTok s k i) := by
  obtain ⟨j,d,h⟩ := v.destination k i u
  obtain ⟨_,a,y,_⟩ := s.target_ok (v.inside k i u).2
  have w : destTok s k i = (pathAt s (target k) j,center) := by
    simp only [destTok,pathAt,y,a,d,targetZ,Prod.mk_add_mk,add_zero]
    rcases face k with c|c <;> rw [c] <;> simp [axis,Lower.side]; omega
  rw [w]
  exact b.bare h (y.trans e)

theorem allowed (u : f k i) : Allowed s k (destTok s k i) := by
  obtain ⟨g,d⟩ := v.inside k i u
  simp only [Allowed,destTok,ite_true,point,pathAt,Prod.mk_add_mk,add_zero,
    axis_plus (face k),axis_twice]
  right
  refine ⟨d,.inr ?_⟩
  simp only [px]
  unfold band at g; omega

theorem stock {t : Token} (e : (b.updated f k i).has (pathAt s k i) t) :
    ((b.rows k).job i).has (pathAt s k i) t ∨ (f k i ∧ t = destTok s k i) := by
  unfold updated alter at e
  split at e
  next h =>
    obtain ⟨w,m,rfl⟩ := e
    simp [Job.stock,Duo.uses] at m
    rw [v.source k i h]
    by_cases z : w = ((0,1),center)
    · subst w; exact .inr ⟨h,rfl⟩
    exact .inl ⟨w,by simp [Job.stock,Duo.uses]; tauto,rfl⟩
  exact .inl e

theorem legal (h : r+s.len ≤ a.length) : Legal s a r (b.updated f) := by
  have g := b.legal h
  refine ⟨fun k hk => alter_plan (g.plans _ hk) (v.source k),?_,?_⟩
  · intro k p i d t e
    rcases v.stock e with u|⟨u,rfl⟩
    · exact g.bounds k p i d t u
    exact v.allowed u
  intro k hk l hl c i x j y t p q
  rcases v.stock p with m|⟨m,rfl⟩ <;> rcases v.stock q with n|⟨n,d⟩
  · exact g.unique k hk l hl c i x j y t m n
  · subst t; exact (v.empty n c.symm m).elim
  · exact (v.empty m c n).elim
  exact inject_dest c d

end Vacancies
end Board
end
end HP3D.Lower.Patch
