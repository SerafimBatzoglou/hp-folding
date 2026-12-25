module

public import HP3D.PatchRow

/-! Compile a valid assignment of tokens on both faces into a
physical sheet and an inequality for the actual competing search. -/
@[expose] public section
namespace HP3D.Lower.Patch
open Grid FccHP Finset
open scoped Classical
noncomputable section

open Job Slide
abbrev Chart := ℕ → Jobs

variable (s : Slide)
def pathAt (k : ℕ) : Path := fun i =>
  (axis (color k) ((s.frame k).port i),axis (color k) (level k))

def world (b : Chart) (k : ℕ) :=
  domain (color k) (pathAt s k) (b k) 0 (s.size k)

def Allowed (k : ℕ) (t : Token) :=
  if t.2 = .center then point (color k) t.1 ∈ s.room k
  else 0 ≤ axis (color k) t.1.2 ∧ axis (color k) t.1.2 < s.N

structure Legal (a : Gaps) (r : ℕ) (b : Chart) : Prop where
  plans : ∀ k ≤ s.last, Plan (s.localData a r k) (b k)
  bounds : ∀ k ≤ s.last, ∀ i ≤ s.size k, ∀ t, (b k i).has (pathAt s k i) t → Allowed s k t
  unique : ∀ k ≤ s.last, ∀ l ≤ s.last, color k = color l →
    ∀ i ≤ s.size k, ∀ j ≤ s.size l, ∀ t,
      (b k i).has (pathAt s k i) t → (b l j).has (pathAt s l j) t → k = l ∧ i = j

theorem path_linear (k : ℕ) : linear (pathAt s k) := by
  intro i
  have v := face k
  simp only [pathAt,s.next_port,Prod.mk_add_mk,add_zero]
  congr 1
  rcases v with e|e <;> rw [e] <;> simp [axis,side]; omega

theorem path_start (k i : ℕ) :
    Job.start (color k) (pathAt s k i) = (s.frame k).pointAt i := by
  rw [s.at_start]
  simp only [Job.start,point,pathAt,Prod.mk_add_mk,axis_minus (face k),axis_twice,add_zero]

variable {s} {k l : ℕ} {a : Gaps} {b : Chart} {r : ℕ}

theorem allowed_in {c : Cell} {t : Token}
    (v : Allowed s k t) (e : c ∈ land (color k) t) : c ∈ s.room k := by
  unfold Allowed at v
  split at v
  next w =>
    have d : c = point (color k) t.1 := by simpa [land,w] using e
    rwa [d]
  next w =>
    have u := into (face k) e w
    exact .inr ⟨by rw [u.2.1]; exact v,.inl (slot_outside _ _ _ _ u)⟩

namespace Legal
variable (v : Legal s a r b)
include v

theorem inside (hk : k ≤ s.last) : world s b k ⊆ s.room k := by
  rintro c ⟨i,_,l,e⟩
  obtain ⟨t,w,u⟩ := Job.owns e
  exact allowed_in (v.bounds k hk i l t w) u

theorem apart (g : k < l) (hl : l ≤ s.last) : ∀ c ∈ world s b k, c ∉ world s b l := by
  rintro c ⟨i,_,e,f⟩ ⟨j,_,u,d⟩
  obtain ⟨t,x,z⟩ := Job.owns f
  obtain ⟨w,y,h⟩ := Job.owns d
  obtain ⟨a,rfl⟩ := conflict (face k) (face l) z h
  exact g.ne (v.unique k (g.le.trans hl) l hl a i e j u t x y).1

theorem build (h : r+s.len ≤ a.length) :
    ∃ B, s.Build (Profile.segment a r s.len) (world s b) B ∧
      ∀ k ≤ s.last, ∀ i ≤ s.size k, report (color k) (pathAt s k i) (b k i) ⊆ B k := by
  have row (k : ℕ) (hk : k ≤ s.last) :
      ∃ B, Placed (s.contents (Profile.segment a r s.len) k)
        (world s b k) ((s.row k).pointAt 0) ((s.row k).pointAt (s.size k)) (7*s.size k) B ∧
        ∀ i ≤ s.size k, report (color k) (pathAt s k i) (b k i) ⊆ B := by
    have j := s.local_len h hk
    have x : exclusive (pathAt s k) (b k) (s.localData a r k).length := by
      rw [j]
      exact fun i l m g t f u => (v.unique k hk k hk rfl i l m g t f u).2
    obtain ⟨B,u,f⟩ := (v.plans k hk).assemble (face k) (path_linear s k) x
    rw [j,path_start,path_start] at u
    rw [j] at f
    exact ⟨B,s.to_chain h hk u,f⟩
  choose! B q w using row
  exact ⟨B,⟨Profile.size h,q,fun _ l => v.inside l,fun _ _ e l => v.apart e l⟩,w⟩

theorem earns (h : r+s.len ≤ a.length) :
    ∃ B, credit (Profile.segment a r s.len) B ≤ 10*gain 6 (Profile.segment a r s.len) + 176280 ∧
      ∀ k ≤ s.last, ∀ i ≤ s.size k, report (color k) (pathAt s k i) (b k i) ⊆ B := by
  obtain ⟨B,g,f⟩ := v.build h
  obtain ⟨C,d,e⟩ := g.earns
  exact ⟨C,e,fun k l i t => (f k l i t).trans (d k l)⟩

end Legal
end
end HP3D.Lower.Patch
