module

public import CubicHP.ElasticClock

/-! A finite certificate with the clock erased. Contacts are between
distinct stamp indices before the terminal, which may be a dummy. -/
@[expose] public section
namespace CubicHP.Ratio.Elastic
open Weave

def check (r : Route) (gs : List Spec) (E : List Edge) (pay : ℕ) : Bool :=
  legal r.flatten && start r.flatten = (0,0,0) &&
  r.map spec = gs && pay ≤ E.length && E.Nodup &&
  E.all fun z => z.1 < z.2 && z.2 < r.length && Adj (mark r z.1) (mark r z.2)

def draw (r : Route) (t : Clock) := paint (plan t 0 r)

structure Stamps (H : ℕ → Prop) (d : ℕ) (t : Clock) (gs : List Spec) : Prop where
  first : t 0 = 0
  last : t gs.length = d
  hyd : ∀ j < gs.length, H (t j)
  fit : Fits t 0 gs

variable {H : ℕ → Prop} {d i j pay : ℕ} {t : Clock} {r : Route}
  {gs : List Spec} {E : List Edge}

theorem Stamps.inj (u : Stamps H d t gs) (a : i ≤ gs.length) (b : j ≤ gs.length)
    (eq : t i = t j) : i = j := by
  rcases lt_trichotomy i j with l|l|l
  · have := u.fit.sep l b
    omega
  · exact l
  have := u.fit.sep l a
  omega

theorem Stamps.loc (u : Stamps H d t (r.map spec)) (a : i ≤ r.length) :
    draw r t (t i) = mark r i := by
  have h := (reached u.fit a).2
  simpa [draw,u.first] using h

/-- Soundness for arbitrary slack at each adjustable edge. -/
theorem verified (a : check r gs E pay) (u : Stamps H d t gs) :
    Template false false false d H pay (draw r t) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at a
  obtain ⟨⟨⟨⟨⟨l,o⟩,rfl⟩,k⟩,distinct⟩,pairs⟩ := a
  have v := valid (l := plan t 0 r) (by simpa using l) (plan_ready t 0 r)
  have len : width (plan t 0 r) = d := by
    have q := duration u.fit
    have last := u.last
    simp only [Nat.zero_add,u.first,List.length_map] at q last
    exact q.symm.trans last
  have run := v.run
  rw [len] at run
  refine ⟨run,?_,?_,?_,?_⟩
  · simp [draw,o]
  · rw [← len]; exact end_paint _
  · intro j h; exact v.inside j (by omega)
  let f (z : Edge) : Edge := (t z.1,t z.2)
  have bounds : ∀ z ∈ E.toFinset, z.1 < z.2 ∧ z.2 < (r.map spec).length := by
    intro z hz
    rw [List.length_map]
    exact (pairs z (List.mem_toFinset.mp hz)).1
  have inj : Set.InjOn f (↑E.toFinset : Set Edge) := by
    intro x hx y hy eq
    obtain ⟨s,b⟩ := bounds x hx
    obtain ⟨g,c⟩ := bounds y hy
    exact Prod.ext (u.inj (s.trans b).le (g.trans c).le (congrArg Prod.fst eq))
      (u.inj b.le c.le (congrArg Prod.snd eq))
  refine ⟨E.toFinset.image f,?_,?_⟩
  · rw [Finset.card_image_iff.mpr inj,List.toFinset_card_of_nodup distinct]
    exact k
  intro z hz
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨s,b⟩ := bounds x hx
  have e := u.fit.sep b le_rfl
  rw [u.last] at e
  refine ⟨show t x.2 ≤ d by omega,u.fit.sep s b.le,u.hyd _ (s.trans b),u.hyd _ b,?_⟩
  change Adj (draw r t (t x.1)) (draw r t (t x.2))
  rw [List.length_map] at b
  rw [u.loc (s.trans b).le,u.loc b.le]
  exact (pairs x (List.mem_toFinset.mp hx)).2

end CubicHP.Ratio.Elastic
