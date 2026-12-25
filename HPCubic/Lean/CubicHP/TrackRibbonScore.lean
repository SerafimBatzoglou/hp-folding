module

public import CubicHP.TrackRibbonRun

/-! An edge list certified on the unstretched path stays valid at
arbitrary heights. Index separation can only increase. -/
@[expose] public section
namespace CubicHP.Ratio.Slide.Ribbon
open Weave Elastic

def tick : Trace → ℕ → ℕ
  | [], i => i
  | _::_, 0 => 0
  | (_,h)::l, i+1 => 2*h+1 + tick l i

def site (k : ℕ) (s : Segment) (i : ℕ) := startAt k (s.drop i)

variable {l : Trace} {i j k : ℕ}

theorem tick_zero (l : Trace) : tick l 0 = 0 := by cases l <;> rfl

theorem tick_last (l : Trace) : tick l l.length = Elastic.width l := by
  induction l with
  | nil => rfl
  | cons z l ih => obtain ⟨e,h⟩ := z; rw [List.length_cons,tick,ih,Elastic.width]

theorem tick_next (l : Trace) (i : ℕ) : tick l i < tick l (i+1) := by
  induction l generalizing i with
  | nil => exact Nat.lt_succ_self _
  | cons z l ih =>
    obtain ⟨e,h⟩ := z
    cases i with
    | zero => rw [tick,tick]; omega
    | succ i => rw [tick,tick]; exact Nat.add_lt_add_left (ih _) _

theorem tick_strict (l : Trace) : StrictMono (tick l) :=
  strictMono_nat_of_lt_succ (tick_next l)

theorem tick_site (k : ℕ) (l : Trace) (i : ℕ) : paint k l (tick l i) = site k (shape l) i := by
  induction l generalizing i with
  | nil => simp [paint,site,shape,startAt]
  | cons z l ih =>
    obtain ⟨e,h⟩ := z
    cases i with
    | zero => rw [tick_zero,first]; rfl
    | succ i =>
      rw [tick,tail _ _ _ _ (by omega),Nat.add_sub_cancel_left,ih]
      rfl

def check (k : ℕ) (s : Segment) (hot : List ℕ) (E : List Edge) : Bool :=
  legal k s && startAt k s = (0,0,0) && E.Nodup &&
    E.all fun p => p.1+1 < p.2 && p.2 ≤ s.length && p.1 ∈ hot && p.2 ∈ hot &&
      Adj (site k s p.1) (site k s p.2)

def Hot (H : ℕ → Prop) (l : Trace) (hot : List ℕ) := ∀ i ∈ hot, H (tick l i)

theorem wins {E : List Edge} {hot : List ℕ} {H : ℕ → Prop} {c : ℕ}
    (ok : check k (shape l) hot E) (u : Hot H l hot) (pay : c ≤ E.length) :
    Wins (paint k l) (Elastic.width l) H c := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨_,distinct⟩,pairs⟩ := ok
  let f (z : Edge) : Edge := (tick l z.1,tick l z.2)
  have inj : Set.InjOn f (↑E.toFinset : Set Edge) := by
    intro x _ y _ eq
    exact Prod.ext ((tick_strict l).injective (congrArg Prod.fst eq))
      ((tick_strict l).injective (congrArg Prod.snd eq))
  refine ⟨E.toFinset.image f,?_,?_⟩
  · rw [Finset.card_image_iff.mpr inj,List.toFinset_card_of_nodup distinct]
    exact pay
  intro z hz
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨⟨⟨⟨s,b⟩,a⟩,h⟩,q⟩ := pairs x (List.mem_toFinset.mp hx)
  simp only [shape,List.length_map] at b
  have m := (tick_strict l).monotone b
  rw [tick_last] at m
  refine ⟨m,lt_of_le_of_lt (tick_next l x.1) (tick_strict l s),u _ a,u _ h,?_⟩
  change Adj (paint k l (tick l x.1)) (paint k l (tick l x.2))
  rw [tick_site,tick_site]; exact q

end CubicHP.Ratio.Slide.Ribbon
