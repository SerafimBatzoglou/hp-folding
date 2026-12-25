module

public import HP3D.SkewCrop

/-! Choose one phase in each trimmed interval. Sum the panel bills and preserve the freedom to shift every row before capping the face. -/
@[expose] public section
namespace HP3D.Profile.Runs.Skew
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


noncomputable section
open Parse

variable {t : Sample} {n B M P W w s : ℕ} {p V δ : ℝ} {x y b : Gaps} {f : Bool}
  {F : Fin n → List Bool}

structure Setup (F : Fin n → List Bool) (f : Bool)
    (B M W w s : ℕ) (V p δ : ℝ) (b : Gaps) : Prop where
  ready : Ready B W w s p δ F
  bill : (n:ℝ)*((M:ℝ)*(V-δ)+M) ≤ demand F + 3/2*n + positives b
  close : ∀ a : Fin n → Fin s, ∃ k, k ≤ 6*(n*B)+23*n+4 ∧
    Half (radius w n) f b k (retained F w f a)

theorem crop_place {r : Bool} {a v : Gaps} (d : orient r a=x++v++y)
    :
    ∃ u t : Gaps, a=u++orient r v++t := by
  cases r
  · exact ⟨x,y,d⟩
  exact ⟨y.reverse,x.reverse,by simpa [orient] using congrArg List.reverse d⟩

theorem Scale.setup (g : Scale t n B M P W w s V p δ) (q : Sweep.Piece t f B b) :
    ∃ F : Fin n → List Bool, Setup F f B M W w s V p δ b := by
  obtain ⟨x,y,rfl,c⟩ := g.crop q
  choose u F h using g.slot c
  have d : Depth.Schedule u B P x := ⟨c.size,fun i => (h i).2⟩
  have v : Ready B W w s p δ F := ⟨fun i => (h i).1.fits,fun i => (h i).1.wide,
    fun i => (h i).1.freq,fun i => (h i).1.upper⟩
  refine ⟨F,v,?_,?_⟩
  · have k (i : Fin n) : (M:ℝ)*(V-δ)+M ≤ needed (F i)+3/2+positives (u i) := by
      have r := (h i).1.bill
      rw [(Parse.oriented ..).2.1] at r
      exact r
    have a := sum_le_sum (s:=univ) fun i _ => k i
    simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at a
    have p' : (∑ i, (positives (u i):ℝ)) ≤ positives (x++y) := by
      exact_mod_cast (d.positives_le.trans (show positives x ≤ positives (x++y) by
        rw [positives_add]; omega))
    unfold demand
    linarith only [a,p']
  choose l b r o z e using fun i => (h i).1.real
  have y' : Depth.Schedule (fun i => orient (Sweep.dir n f i) (b i)) B P x := by
    refine ⟨c.size,?_⟩
    intro i
    obtain ⟨j,m,a,v,w⟩ := d.place i
    obtain ⟨s,t,h⟩ := crop_place (e i).1
    rw [h,List.length_append,List.length_append] at w
    exact ⟨j++s,t++m,by rw [a,h]; simp,by rw [List.length_append]; omega,
      by rw [List.length_append]; omega⟩
  have := g.high
  have := g.room.count
  intro a
  have t := stack (fun i => (e i).2) v y' g.room g.slack (by omega) a
  exact t.close g.room.count g.room.bound (by omega) c.extra

end

end HP3D.Profile.Runs.Skew
