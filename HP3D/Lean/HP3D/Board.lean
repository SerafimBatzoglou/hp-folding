module

public import HP3D.Home

/-! Turn row-by-row conditions into global resource exclusivity.
Only the columns actually requested must have a vacancy. -/
@[expose] public section
namespace HP3D.Lower.Patch
open Grid FccHP Finset
open scoped Classical
noncomputable section

open Slide Tier Mode
structure Board (s : Slide) (a : Gaps) (r : ℕ) where
  rows : ℕ → Line
  exactData : ∀ k ≤ s.last, (rows k).a = s.localData a r k
  side : ∀ k ≤ s.last, (rows k).sideClear
  host : ∀ k ≤ s.last, ∀ i < (rows k).n, ∀ x t, t ≠ center → (rows k).abroad i x t →
    s.active k ∧ ∃ j < (rows (target k)).n, (rows (target k)).free j t ∧
      pathAt s k i+(x,1) = pathAt s (target k) j

variable {s : Slide} {a : Gaps} {r k l i j : ℕ} {t : Tier} {q : Token} {x u : ℤ}

theorem level_at (s : Slide) (k i : ℕ) :
    (pathAt s k i).2 = axis (color k) (level k) := rfl

theorem parallel_rows (e : color k = color l)
    (d : axis (color k) (level k) = axis (color l) (level l)) : k = l := by
  rw [e] at d
  exact Slide.unique e (axis_inj d)

namespace Board
variable (b : Board s a r)
include b

theorem size (h : r+s.len ≤ a.length) (hk : k ≤ s.last) :
    (b.rows k).n = s.size k := by rw [Line.n,b.exactData k hk,s.local_len h hk]

theorem home_guest (e : color k = color l) (hk : k ≤ s.last)
    (d : t ≠ center) (v : (b.rows k).abroad i x t) (hi : i < (b.rows k).n)
    (f : (b.rows l).home j u t) (g : pathAt s k i+(x,1) = pathAt s l 0+(u,0)) :
    False := by
  obtain ⟨a,m,_,free,p⟩ := b.host k hk i hi x t d v
  have w := (s.target_ok a).2.2.1
  have y := p.symm.trans g
  have z := congrArg Prod.snd y
  simp only [Prod.snd_add,level_at,add_zero] at z
  have o := parallel_rows (w.trans e) z
  subst l
  rw [linear_at (path_linear s _) m] at y
  have c : (m:ℤ) = u := congrArg Prod.fst (add_left_cancel y)
  subst u
  exact Line.free_clear free d f

theorem different (hk : k ≤ s.last) (hl : l ≤ s.last) (e : color k = color l)
    (f : (b.rows k).Wants (pathAt s k) i q) (g : (b.rows l).Wants (pathAt s l) j q) :
    k = l ∧ i = j := by
  rcases Line.parts (path_linear s k) f with ⟨x,t,rfl,v⟩|⟨x,t,rfl,d,r,v⟩ <;>
    rcases Line.parts (path_linear s l) g with ⟨u,w,h,m⟩|⟨u,w,h,y,z,m⟩ <;>
    obtain ⟨eq,rfl⟩ := Prod.mk.inj h
  · have z := congrArg Prod.snd eq
    simp only [Prod.snd_add,level_at,add_zero] at z
    obtain rfl := parallel_rows e z
    have a := add_left_cancel eq
    obtain rfl : x = u := congrArg Prod.fst a
    exact ⟨rfl,Line.home_same v m⟩
  · exact (b.home_guest e.symm hl y m z v eq.symm).elim
  · exact (b.home_guest e hk d v r m eq).elim
  have w := congrArg Prod.snd eq
  simp only [Prod.snd_add,level_at,add_left_inj] at w
  obtain rfl := parallel_rows e w
  rw [linear_at (path_linear s k) i,linear_at (path_linear s k) j,add_assoc,add_assoc] at eq
  exact ⟨rfl,Line.away_same (b.side k hk) r z v m (congrArg Prod.fst (add_left_cancel eq))⟩

theorem in_room (h : r+s.len ≤ a.length) (hk : k ≤ s.last)
    (f : (b.rows k).Wants (pathAt s k) i q) : Allowed s k q := by
  cases f with
  | station l =>
    rw [b.size h hk] at l
    simp only [Allowed,ite_true]
    left
    change Job.start (color k) (pathAt s k i) ∈ _
    rw [path_start]; exact s.frame_spine l
  | main _ g _ =>
    simp only [Allowed,g,ite_false,level_at,axis_twice]; exact s.good_level hk
  | loaned _ g _ =>
    simp only [Allowed,g,ite_false,Prod.snd_add,level_at,add_zero,axis_twice]; exact s.good_level hk
  | guest l g m =>
    obtain ⟨a,j,_,_,z⟩ := b.host k hk i l _ _ g m
    obtain ⟨f,_,c,_⟩ := s.target_ok a
    simp only [Allowed,g,ite_false,z,level_at,c,axis_twice]
    exact s.good_level f

def chart : Chart := fun k => (b.rows k).job

theorem legal (h : r+s.len ≤ a.length) : Legal s a r b.chart := by
  refine ⟨?_,?_,?_⟩
  · intro k hk
    rw [← b.exactData _ hk]
    exact (b.rows k).plan
  · intro k hk i l t u
    rw [← b.size h hk] at l
    obtain ⟨_,_,_,v⟩ := Line.regroup (path_linear s _) l u
    exact b.in_room h hk v
  intro k hk l hl e i d j g t u v
  rw [← b.size h hk] at d
  rw [← b.size h hl] at g
  obtain ⟨m,_,w,f⟩ := Line.regroup (path_linear s _) d u
  obtain ⟨n,_,x,y⟩ := Line.regroup (path_linear s _) g v
  obtain ⟨rfl,rfl⟩ := b.different hk hl e f y
  exact ⟨rfl,w.symm.trans x⟩

end Board
end
end HP3D.Lower.Patch
