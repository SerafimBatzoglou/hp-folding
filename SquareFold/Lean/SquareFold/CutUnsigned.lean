module

public import SquareFold.CutRoute

/-! Strengthening of DrawingShare, DrawingOffer, DrawingRise, DrawingVertical, DrawingLink, DrawingSide, DrawingEven, DrawingSplit, DrawingOdd with monotone arms. -/
@[expose] public section
open SquareFold.Sweep

namespace SquareFold.Drawing
open SquareHP Rung
open Rung.Layer (point onArms)

theorem share_pays_up {R : ℤ} {M : ℤ → Prop} (hr : 4 < R)
    (b : M R) (x : M 2) (y : M (R-2)) :
    Uphill 6 6 2 2 R M (1+point (R-2-2)) := by
  have v : valid 6 := Or.inr (Or.inl rfl)
  apply Uphill.one share climb_share v v hr
  have hit : share.Earn R M (2,R) := by
    refine ⟨?_,?_,?_,?_,?_,?_,x,b,?_⟩
    all_goals simp only [onArms]
    all_goals try omega
    rw [Tile.place,ite_eq_left le_rfl,Tile.place,ite_eq_right (by omega),sub_self]
    decide
  exact share.with_rung (Or.inl (by decide)) x y {(2,R)} (by simpa using hit)
    (by simp)

end SquareFold.Drawing

namespace SquareFold.Drawing
open SquareHP Rung
open Rung.Layer (point)

def Supplies (f g : ℕ) (d b R : ℤ) (M : ℤ → Prop) (v : ℤ) :=
  ∃ j : ℕ, v = 2*((j:ℤ)+1) ∧ Uphill f g d b R M (j+point (R-d-b))

variable {D E U f g : ℕ} {d e r R v : ℤ} {M : ℤ → Prop}

theorem Supplies.flip (h : Supplies f g d e R M v) :
    Supplies (Replay.flip f) (Replay.flip g) e d R (fun i => M (R-i)) v := by
  obtain ⟨j,q,t⟩ := h
  exact ⟨j,q,by rw [show R-e-d=R-d-e by omega]; exact t.flip⟩

theorem single_route_up (q : Uphill f g d e R M (point (R-d-e))) :
    Supplies f g d e R M 2 :=
  ⟨0,rfl,by simpa only [zero_add]⟩

theorem pair_route_up (q : Uphill f g d e R M (1+point (R-d-e))) :
    Supplies f g d e R M 4 := ⟨1,rfl,q⟩

theorem Request.finish_up (h : Request D E U d e r R M)
    (q : Uphill f g d e R M (point (R-d-e))) (hg : flat g)
    (w : west g) (b : r ≠ 2 → east g) (nz : U ≠ 0) :
    Supplies f 6 d (e+r) R M 4 := by
  have := h.sizes
  exact pair_route_up (q.extend hg w b (by omega) (by omega) h.room h.x h.z)

end SquareFold.Drawing

namespace SquareFold.Drawing
open SquareHP Rung
open Rung.Layer (point)

variable {d e R : ℤ} {M : ℤ → Prop}

theorem rise_route_up (hd : 4 ≤ d) (he : 2 ≤ e) (ed : d%2=0) (ee : e%2=0)
    (room : d+e < R) (x : M d) (y : M (R-e)) :
    Uphill 6 (if e=2 ∨ 6 ≤ d then 3 else 1) d e R M (point (R-d-e)) := by
  by_cases big : 6 ≤ d ∧ 4 ≤ e
  · rw [ite_eq_left (Or.inr big.1)]
    exact .basic (highRise big.1 big.2 ed ee) climb_highRise (by unfold valid; decide)
      (by unfold valid; decide) (Or.inl (by omega)) room x y
  rw [show (if e=2 ∨ 6 ≤ d then 3 else 1 : ℕ) = (if e=2 then 3 else 1) by
    split_ifs <;> omega]
  exact .basic (lowRise hd he ed ee) climb_lowRise (by unfold valid; decide)
    (by unfold valid; split <;> decide) (Or.inl (by omega)) room x y

end SquareFold.Drawing

namespace SquareFold.Drawing
open SquareHP Rung
open Rung.Layer (point)

namespace Request
variable {D E U g : ℕ} {d e r R v : ℤ} {M : ℤ → Prop}

theorem vertical_even_up (h : Request D E U d e r R M) (ed : D%2=0)
    (option : (g,v) ∈ Replay.even 6 D E U) : Supplies 6 g d (e+r) R M v := by
  have sz := h.sizes
  have dl := h.xSize.lower
  have ec := h.xSize.parity
  have room := h.room
  have pd := h.dx
  simp only [Replay.even,show (6:ℕ) ≠ 7 by decide,↓reduceIte] at option
  by_cases a : D=2
  · rw [ite_eq_left a] at option
    split at option
    · simp only [List.mem_singleton,Prod.mk.injEq] at option
      obtain ⟨rfl,rfl⟩ := option
      have goal := share_pays_up (M := M) (R := R) (by omega) h.oldY
        (by rw [show (2:ℤ)=d by omega]; exact h.x)
        (by rw [show (2:ℤ)=e by omega]; exact h.y)
      rw [show d=2 by omega,show e+r=2 by omega]
      exact pair_route_up goal
    simp at option
  rw [ite_eq_right a] at option
  have q := rise_route_up (d := d) (e := e) (by omega) (by omega) (by omega) (by omega)
    (by omega) h.x h.y
  split at option
  · split at option
    · simp only [List.mem_singleton,Prod.mk.injEq] at option
      obtain ⟨rfl,rfl⟩ := option
      apply h.finish_up q
      · unfold flat; split <;> decide
      · unfold west; split <;> decide
      · intro ne
        rw [ite_eq_left (by omega)]
        unfold east
        decide
      omega
    simp at option
  simp only [List.mem_singleton,Prod.mk.injEq] at option
  obtain ⟨rfl,rfl⟩ := option
  rw [show e+r=e by omega]
  apply single_route_up
  apply q.trim
  left
  unfold flat west east
  split_ifs <;> omega

theorem high_change_up (h : Request D E U d e r R M) (od : D%2=1) (he : 5 ≤ E) :
    Supplies 7 (if U=0 then 3 else 6) d (e+r) R M (if U=0 then 2 else 4) := by
  have sz := h.sizes
  have := h.ySize.lower
  have := h.xSize.parity
  have := h.room
  have q := Uphill.basic (highSwitch (d := d) (e := e) (by omega) (by omega)
    (by omega) (by omega)) climb_switch (by unfold valid; decide) (by unfold valid; decide)
    (Or.inl (by omega)) (by omega) h.x h.y
  split
  · rw [show e+r=e by omega]
    exact single_route_up q
  exact h.finish_up q (by unfold flat; decide) (by unfold west; decide)
    (by intro; unfold east; decide) ‹_›

end Request
end SquareFold.Drawing

namespace SquareFold.Drawing
open SquareHP Rung
open Rung.Layer (point)

variable {d e R n x h : ℤ} {f g k : ℕ} {M : ℤ → Prop} {F I G J : Prop}

theorem via_up (p : Layer d e h x F I G J) (up : Ascends p) (a : flat f) (b : flat g)
    (fi : F → west f) (ii : I → east f) (go : west g → G) (jo : east g → J)
    (room : d+e < R) (pay : p.Pays n R M k) : Uphill f g d e R M k :=
  .one (horizontal a b p fi ii go jo) (climb_flat up) (Or.inl a) (Or.inl b) room
    (horizontal_pays a b p fi ii go jo pay)

theorem tall_route_up (a : flat f) (hh : 3 ≤ h) (hd : h ≤ d) (he : h ≤ e)
    (ed : d%2=h%2) (ee : e%2=h%2) (room : d+e < R) (X : M d) (Y : M (R-e)) :
    Uphill f 3 d e R M (point (R-d-e)) :=
  let p := pair (tall d h hh hd ed) (tall e h hh he ee)
  via_up p (Ascends.pair_of rising_tall rising_tall) a (by unfold flat; decide) False.elim False.elim (fun _ => trivial)
    (fun _ => trivial) room (p.basic (n := R+1) room (by omega) X Y)

theorem link_route_up (a : flat f) (b : flat g) (hd : 2 ≤ d) (he : 2 ≤ e)
    (ed : d%2=0) (ee : e%2=0)
    (gl : west g → west f ∨ d=2) (gr : east g → east f ∨ e=2)
    (room : d+e < R) (X : M d) (Y : M (R-e)) :
    Uphill f g d e R M (point (R-d-e)) :=
  let p := pair (link d hd ed (west f)) (link e he ee (east f))
  via_up p (Ascends.pair_of rising_link rising_link) a b id id gl gr room (p.basic (n := R+1) room (by omega) X Y)

variable {D E U : ℕ} {r : ℤ}

theorem Request.rise_up (h : Request D E U d e r R M) (a : flat f) (ed : D%2=0) :
    Uphill f (if min D E ≥ 4 then 3 else risen f D E) d e R M (point (R-d-e)) := by
  have := h.sizes
  have := h.xSize.lower
  have := h.ySize.lower
  have := h.xSize.parity
  have := h.room
  split
  · exact tall_route_up (h := 4) a (by decide) (by omega) (by omega) (by omega) (by omega)
      (by omega) h.x h.y
  obtain ⟨b,w,u⟩ := risen_bits a D E
  exact link_route_up a b (by omega) (by omega) (by omega) (by omega)
    (fun q => (w.mp q).imp_right (fun _ => by omega))
    (fun q => (u.mp q).imp_right (fun _ => by omega)) (by omega) h.x h.y

end SquareFold.Drawing

namespace SquareFold.Drawing
open SquareHP Rung
open Rung.Layer (point)

variable {d e r R : ℤ} {D E U f : ℕ} {M : ℤ → Prop}

theorem slide_up (hf : flat f) (hd : 2 ≤ d) (he : 2 ≤ e) (ed : d%2=0) (ee : e%2=0)
    (b : 2 < d → west f) (c : east f) (eq : E=2 → e=2)
    (room : d+e < R) (oldY : M R) (x : M d) (y : M (R-e)) :
    Supplies f (flag E) d e R M 4 := by
  let p := slideRight d e hd he ed ee
  obtain ⟨a,w,j⟩ := flag_rules E
  exact pair_route_up (via_up p ascends_slide hf a b (fun _ => c) w (eq ∘ j) room
    (p.pays_right (n := R+1) room (by omega) hd he oldY x y))

theorem partners_up (hf : flat f) (hd : 4 ≤ d) (he : 2 ≤ e) (par : d%2=e%2)
    (permit : e%2=1 ∨ e=2 ∨ east f ∨ 6 ≤ d)
    (hr : 2 ≤ r) (er : r%2=0) (eq : U=2 → r=2)
    (room : d+(e+r) < R) (x : M d) (y : M (R-e)) (z : M (R-(e+r))) :
    Supplies f (flag U) d (e+r) R M 4 := by
  let p := (prepare (d-2) e (east f) (by omega) he (by omega)
    (permit.imp_right (fun h => h.imp_right (fun b => b.imp_right (fun _ => by omega))))).2
  obtain ⟨a,w,j⟩ := flag_rules U
  have last : M (d-2+2) := by rwa [sub_add_cancel]
  have hit := p.pays_partners (n := R+1) hr er (by omega) (by omega) last y z
  have q := via_up (p.partners hr er) (ascends_partners ascends_prepare) hf a False.elim id w (eq ∘ j) (by omega) hit
  rw [sub_add_cancel] at q
  exact pair_route_up q

theorem Request.partners_up (h : Request D E U d e r R M) (hf : flat f)
    (hd : 4 ≤ D) (nz : U ≠ 0)
    (ok : E%2=1 ∨ E=2 ∨ f=2 ∨ f=3 ∨ D ≥ 6) :
    Supplies f (flag U) d (e+r) R M 4 := by
  have := h.sizes
  have := h.xSize.lower
  have := h.ySize.parity
  exact Drawing.partners_up hf (by omega) (by omega) (by omega)
    (by unfold east; omega) (by omega) (by omega) (by omega) h.room h.x h.y h.z

end SquareFold.Drawing

namespace SquareFold.Drawing.Request

variable {D E U f g : ℕ} {d e r R v : ℤ} {M : ℤ → Prop}

theorem turn_allowed_up (h : Request D E U d e r R M) (hf : flat f) (ed : D%2=0)
    (nz : U ≠ 0) (ok : (D ≥ 4 ∧ E ≥ 4) ∨ (D=2 ∧ (min E U=2 ∨ f=2 ∨ f=3))) :
    Supplies f 6 d (e+r) R M 4 := by
  have q := h.rise_up hf ed
  have := h.sizes
  split at q
  · exact h.finish_up q (by unfold flat; decide) (by decide) (by intro; decide) nz
  obtain ⟨a,b,c⟩ := risen_bits hf D E
  exact h.finish_up q a (b.mpr (Or.inr (by omega)))
    (fun _ => c.mpr (by unfold east; omega)) nz

theorem flat_even_up (h : Request D E U d e r R M) (hf : flat f) (ed : D%2=0)
    (option : (g,v) ∈ Replay.even f D E U) : Supplies f g d (e+r) R M v := by
  have small := hf
  unfold flat at small
  rw [Replay.even,ite_eq_right (by omega : f ≠ 7),ite_eq_right (by omega : f ≠ 6)] at option
  split at option
  · rcases List.mem_append.mp option with s|s
    · split at s
      · rename_i ok
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp s)
        exact h.partners_up hf ok.1 ‹U ≠ 0› (by omega)
      simp at s
    split at s
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp s)
      exact h.turn_allowed_up hf ed ‹_› ‹_›
    simp at s
  have := h.sizes
  have := h.xSize.parity
  have := h.room
  rw [show e+r=e by omega]
  rcases List.mem_append.mp option with s|s
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp s)
    exact single_route_up (h.rise_up hf ed)
  split at s
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp s)
    exact slide_up (E := E) hf (by omega) (by omega) (by omega) (by omega)
      (by unfold west; omega) (by unfold east; omega) (by omega) (by omega) h.oldY h.x h.y
  simp at s

theorem even_up (h : Request D E U d e r R M) (hf : valid f) (ed : D%2=0)
    (option : (g,v) ∈ Replay.even f D E U) : Supplies f g d (e+r) R M v := by
  rcases hf with a|rfl|rfl
  · exact h.flat_even_up a ed option
  · exact h.vertical_even_up ed option
  simp [Replay.even] at option

end SquareFold.Drawing.Request

namespace SquareFold.Drawing
open SquareHP Rung
open Rung.Layer (point onArms)

variable {f : ℕ} {e R : ℤ} {M : ℤ → Prop}

theorem low_prefix_up (he : 3 ≤ e) (ee : e%2=1) (room : 1+e < R) :
    Uphill 7 3 1 e R M 0 :=
  Uphill.one (lowStart he ee) climb_start (by unfold valid; decide) (by unfold valid; decide)
    room ⟨∅,le_rfl,by simp⟩

theorem side_prefix_up (hf : flat f) (b : east f) (he : 3 ≤ e) (ee : e%2=1)
    (room : 1+e < R) (y : M (R-e)) (oldY : M R) : Uphill f 1 1 e R M 1 := by
  let p := pair straight (short e (by omega) ee)
  apply via_up p (Ascends.pair_of rising_straight rising_short) hf (by unfold flat; decide) False.elim (fun _ => b)
    (fun _ => trivial) (by unfold east; omega) room (n := R+1)
  have hit : p.Earn (R+1) R M (R-e,R) := by
    refine ⟨?_,?_,?_,y,oldY,?_,?_,?_⟩
    all_goals simp only [onArms]
    all_goals try omega
    rw [p.right_place room le_rfl,p.right_place room (by omega),sub_self,
      show R-(R-e)=e by omega,p.right_finish,p.right_start]
    decide
  exact ⟨{(R-e,R)},by simp,by simpa using hit⟩

namespace Request
variable {D E U : ℕ} {d r : ℤ}

theorem low_change_up (h : Request D E U d e r R M) (od : D%2=1) (nz : U ≠ 0) :
    Supplies 7 (flag U) d (e+r) R M 4 := by
  have := h.sizes
  have := h.xSize.parity
  have := h.room
  have a := low_prefix_up (e := e) (R := R) (M := M) (by omega) (by omega) (by omega)
  have q := slide_up (f := 3) (d := d-1) (e := r) (E := U) (R := R-1-e)
    (M := fun i => M (1+i)) (by unfold flat; decide) (by omega) (by omega)
    (by omega) (by omega) (by intro; decide) (by decide) (by omega) (by omega)
    (by rw [show 1+(R-1-e)=R-e by omega]; exact h.y)
    (by rw [show 1+(d-1)=d by omega]; exact h.x)
    (by rw [show 1+(R-1-e-r)=R-(e+r) by omega]; exact h.z)
  obtain ⟨j,hj,b⟩ := q
  have result := a.join b
  rw [show 1+(d-1)=d by omega,zero_add,show R-1-e-(d-1)-r=R-d-(e+r) by omega] at result
  exact ⟨j,hj,result⟩


theorem side_change_up (h : Request D E U d e r R M) (hf : flat f) (b : east f)
    (od : D%2=1) (nz : U ≠ 0) :
    Supplies f (sideFlag U) d (e+r) R M 4 := by
  have := h.sizes
  have := h.xSize.parity
  have := h.room
  have a := side_prefix_up hf b (e := e) (by omega) (by omega) (by omega) h.y h.oldY
  have q := link_route_up (d := d-1) (e := r) (f := 1) (g := sideFlag U) (R := R-1-e)
    (M := fun i => M (1+i)) (by unfold flat; decide)
    (by unfold flat sideFlag; split <;> decide) (by omega) (by omega)
    (by omega) (by omega) (fun _ => Or.inl (by decide))
    (by unfold east sideFlag; split <;> omega) (by omega)
    (by rw [show 1+(d-1)=d by omega]; exact h.x)
    (by rw [show 1+(R-1-e-r)=R-(e+r) by omega]; exact h.z)
  have result := a.join q
  rw [show 1+(d-1)=d by omega,show R-1-e-(d-1)-r=R-d-(e+r) by omega] at result
  exact pair_route_up result

end Request
end SquareFold.Drawing

namespace SquareFold.Drawing.Request
open SquareHP Rung
open Rung.Layer (point)

variable {D E U f g : ℕ} {d e r R v : ℤ} {M : ℤ → Prop}

theorem square_up (h : Request D E U d e r R M) (od : D%2=1) (z : U=0) :
    Supplies 3 0 d (e+r) R M 6 := by
  have := h.sizes
  have := h.xSize.parity
  have := h.room
  rw [show e+r=e by omega]
  let p := pair (short d (by omega) (by omega)) (short e (by omega) (by omega))
  have q := p.pays_switch (n := R+1) (by omega) (by omega) h.oldX h.oldY h.x h.y
  rw [show point d=1 by unfold point; split <;> omega,
      show point e=1 by unfold point; split <;> omega] at q
  exact ⟨2,rfl,via_up p (Ascends.pair_of rising_short rising_short) (by unfold flat; decide) (by unfold flat; decide)
    (by intro; decide) (by intro; decide) (by unfold west; omega)
    (by unfold east; omega) (by omega) q⟩

theorem flat_odd_up (h : Request D E U d e r R M) (hf : flat f) (od : D%2=1)
    (option : (g,v) ∈ Replay.odd f D E U) : Supplies f g d (e+r) R M v := by
  have := h.sizes
  have := h.xSize.parity
  have := h.room
  have := h.parity
  have q := tall_route_up (h := 3) hf (by decide) (by omega) (by omega)
    (by omega) (by omega) (by omega) h.x h.y
  rw [Replay.odd,ite_eq_left (show f < 4 from hf)] at option
  split at option
  · rcases List.mem_append.mp option with s|s
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp s)
      rw [show e+r=e by omega]
      exact single_route_up q
    split at s
    · subst f
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp s)
      exact h.square_up od ‹_›
    simp at s
  rcases List.mem_append.mp option with s|s
  · rcases List.mem_append.mp s with t|t
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp t)
      exact h.finish_up q (by unfold flat; decide) (by decide) (by intro; decide) ‹_›
    split at t
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp t)
      exact h.partners_up hf (by omega) ‹_› (by omega)
    simp at t
  split at s
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp s)
    exact h.side_change_up hf ‹2 ≤ f› od ‹_›
  simp at s

theorem odd_up (h : Request D E U d e r R M) (od : D%2=1)
    (option : (g,v) ∈ Replay.odd f D E U) : Supplies f g d (e+r) R M v := by
  by_cases a : f < 4
  · exact h.flat_odd_up a od option
  rw [Replay.odd,ite_eq_right a] at option
  split at option
  · subst f
    rcases List.mem_append.mp option with s|s
    · split at s
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp s)
        exact h.low_change_up od ‹_›
      simp at s
    split at s
    · have q := h.high_change_up od ‹_›
      split at s <;> obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp s)
      · simpa only [‹U=0›,↓reduceIte] using q
      simpa only [‹¬ U=0›,↓reduceIte] using q
    simp at s
  simp at option

theorem unsigned_up (h : Request D E U d e r R M) (hf : valid f)
    (option : (g,v) ∈ (if D%2=0 then Replay.even f D E U else Replay.odd f D E U)) :
    Supplies f g d (e+r) R M v := by
  split at option
  · exact h.even_up hf ‹_› option
  exact h.odd_up (by omega) option

end SquareFold.Drawing.Request
