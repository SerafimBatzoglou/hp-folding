module
public import TriAPX.StripLine

/-! Build a row from left to right. Each step appends a straight
link and one traversal of a strip between its sockets. -/
@[expose] public section
namespace TriAPX.Strip.Line
variable (A : Line) (b : Bool) (n : ℕ)

structure Partial where
  path : Route
  start : path.start = (0,height b)
  finish : path.finish = (A.x n,height b)
  length : path.len = A.time n
  sites : ∀ z, path.visits z → 0 ≤ z.1 ∧ z.1 ≤ A.x n ∧ band b z.2 ∧
    (z.1 = 0 → z.2 = height b) ∧ (b = false → z.1 = A.x n → z.2 = 0)
  trace : ∀ i, i < n → ∀ t, 0 ≤ t → t ≤ steps (A.label i) →
    path.atTime (A.tick i+t) = walk (A.label i) b b t + A.shift i

def zero : A.Partial b 0 where
  path := {
    len := 0
    atTime _ := (0,height b)
    nonneg := le_rfl
    step := by intros; omega
    simple := by intros; omega }
  start := rfl
  finish := rfl
  length := rfl
  sites := by
    rintro z ⟨_,_,_,rfl⟩
    cases b <;> simp [x,height,band]
  trace _ h := absurd h (by omega)

theorem fits {i : ℕ} (h : i < n) {t : ℤ} (u : t ≤ steps (A.label i)) :
    A.tick i+t ≤ A.time n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : i = n
    · subst i
      rw [(A.geometry n).2.1]
      omega
    have := ih (by omega)
    have := A.space n
    rw [time]
    unfold steps
    omega

namespace Partial
variable {A b n} (P : A.Partial b n)

theorem joins : P.path.Meets (A.link b n) := by
  constructor
  · rw [P.finish]
    simp [link,Route.start]
  intro z h g
  have := P.sites z h
  obtain ⟨l,_,y⟩ := A.link_sites b n g
  rw [P.finish]
  exact Prod.ext (by omega) y

def extended := P.path.append (A.link b n) P.joins

theorem meets : P.extended.Meets (A.strip b n) := by
  constructor
  · rw [extended,Route.append_finish,(A.ends b n).1]
    rfl
  intro z h g
  rw [extended,Route.append_finish]
  rw [extended,Route.append_visits] at h
  have := A.strip_sites b n g
  rcases h with h|h
  · have := P.sites z h
    have := A.geometry n
    omega
  obtain ⟨_,l,y⟩ := A.link_sites b n h
  exact Prod.ext (show z.1 = A.socket n by omega) y

theorem duration : P.extended.len = A.tick n := by
  change P.path.len+A.gap n = _
  rw [P.length]
  rfl

def more : A.Partial b (n+1) where
  path := P.extended.append (A.strip b n) P.meets
  start := by rw [Route.append_start,extended,Route.append_start,P.start]
  finish := by rw [Route.append_finish,(A.ends b n).2]
  length := by
    change P.extended.len+steps (A.label n) = _
    rw [P.duration,(A.geometry n).2.1]
  sites z m := by
    rw [Route.append_visits,extended,Route.append_visits] at m
    have := A.geometry n
    have := A.nonneg n
    rcases m with (m|m)|m
    · have := P.sites z m
      exact ⟨by omega,by omega,this.2.2.1,this.2.2.2.1,by intros; omega⟩
    · obtain ⟨l,r,y⟩ := A.link_sites b n m
      exact ⟨by omega,by omega,by rw [y]; cases b <;> simp [band,height],fun _ => y,
        by intros; omega⟩
    obtain ⟨l,r,y,e⟩ := A.strip_sites b n m
    exact ⟨by omega,r,y,by intros; omega,e⟩
  trace i h t l u := by
    by_cases e : i = n
    · subst i
      rw [←P.duration,Route.later _ _ _ l]
      rfl
    have g : A.tick i+t ≤ P.path.len := P.length.symm ▸ A.fits n (by omega : i < n) u
    have w : P.path.len ≤ P.extended.len := le_add_of_nonneg_right (A.space n).le
    rw [Route.earlier _ _ _ (g.trans w),extended,Route.earlier _ _ _ g]
    exact P.trace _ (by omega) t l u

end Partial

def build : (i : ℕ) → A.Partial b i
  | 0 => A.zero b
  | i+1 => (build i).more

end TriAPX.Strip.Line
