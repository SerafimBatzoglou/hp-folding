module

public import SquareHP.GroupClearance

/-! Meeting above the shoulders is impossible. Within one group the
    earlier square protrudes to the left and the later one to the right. -/
@[expose] public section
namespace SquareHP.Rails.Size.Plan
open Draw
variable (P : Plan) (l : ℕ) {a b i k j m : ℕ} {p : Site} {s t : Bool}

theorem spaced_slots (x y : ℕ) (lt : P.place l x < P.place l y) :
    P.place l x+1 < P.place l y := by
  have h : x < y := by
    by_contra! ne
    exact not_le.mpr lt (slot_mono _ _ ne)
  have w := slot_step P.size.baseLink (P.size.pitch l) h
  have strong : 3 ≤ P.size.pitch l := by
    have := P.size.lower
    unfold Size.pitch Size.mobile at *
    split <;> omega
  change P.place l x + P.size.pitch l ≤ P.place l y at w
  omega

def shadow (k j : ℕ) (s : Bool) (x : ℤ) :=
  let z := P.z l j
  let L := (P.axisX l k:ℤ)+setback z s
  L ≤ x ∧ x ≤ L+z+1

theorem shadow_range (H : P.Scaled) (h : Program.Block l)
    (u : P.size.kind l i = .active j s) {x : ℤ} (w : P.shadow l i j s x) :
    P.west l j ≤ x ∧ x ≤ P.east l j := by
  obtain ⟨r,t⟩ := P.slot_range l u
  have m : Monotone (P.axisX l) := (P.timer_mono l 2).monotone
  have := m r
  have := m t
  have := P.active_data l H h (P.from_kind l u).1 s
  unfold west east
  unfold shadow at w
  dsimp only at w
  unfold setback at *
  split at * <;> omega

theorem same_shadow (lt : i < k) (u : P.size.kind l i = .active j s)
    (v : P.size.kind l k = .active j t) {x : ℤ}
    (w : P.shadow l i j s x) (y : P.shadow l k j t x) : False := by
  have e := (P.from_kind l u).2
  have f := (P.from_kind l v).2
  have d : i+1 < k := by rw [e,f] at lt ⊢; exact P.spaced_slots l _ _ lt
  have m : P.axisX l (i+1) < P.axisX l k := P.timer_mono l 2 d
  have step : P.axisX l (i+1) = P.axisX l i+118 := by
    rw [axisX,P.timer_next,listStep,u]
    rfl
  have g := P.group_order l j
  unfold backSlot frontSlot at g
  cases s <;> cases t <;>
    simp only [shadow,setback,Bool.false_eq_true,↓reduceIte] at e f w y <;> omega

theorem no_high (H : P.Scaled) (h : Program.Block l) (cl : P.Clear l a b)
    (lo : a ≤ i) (lt : i < k) (hi : k < b) (u : P.overhang l i p) (v : P.overhang l k p) :
    False := by
  obtain ⟨j,s,e,r,t,_⟩ := u
  obtain ⟨m,d,f,w,y,_⟩ := v
  have x : P.shadow l i j s p.1 := ⟨r,t⟩
  have z : P.shadow l k m d p.1 := ⟨w,y⟩
  have a₀ := P.slot_range l e
  have b₀ := P.slot_range l f
  rcases lt_trichotomy j m with ord|eq|rev
  · have q := P.clear_later l cl ord (P.from_kind l f).1 (by omega) (by omega)
    have := P.shadow_range l H h e x
    have := P.shadow_range l H h f z
    omega
  · subst m
    exact P.same_shadow l lt e f x z
  have := P.before_group l rev
  omega

end SquareHP.Rails.Size.Plan
