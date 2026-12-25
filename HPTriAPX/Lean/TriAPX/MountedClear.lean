module
public import TriAPX.MountedVisit

/-! Separate all strips at once, including every containing pair. -/
@[expose] public section
namespace TriAPX.Slots.Mount
variable {k r s t : ℕ} {T : ℤ} (A : Mount k T r) (B : Mount k T s) {z : Site} {b c : Bool}

theorem footprint (h : (A.draw b).visits z) :
    site k T r 0-T ≤ z.1 ∧ z.1 ≤ site k T r 3+T ∧
    0 ≤ z.2 ∧ z.2 ≤ level k T r+4 ∧
    (z.2 < level k T r-6 → ∃ o, z.1 = site k T r (port (small k r) b o)) := by
  have u := A.high
  have v := A.scale
  have f := A.spacing (show 0 < 3 by decide) (by decide)
  rcases A.includes h with m|⟨o,m⟩
  · rw [inner,Route.shifted] at m
    obtain ⟨l,r',x,y,_⟩ := Exit.rectangle _ _ _ m
    have a := Exit.bounds (m := 2*A.j+2) (by have := A.label; omega) (small k r) 0
    have := A.room
    simp only [shift,Prod.fst_sub,Prod.snd_sub] at l r' x y
    exact ⟨by omega,by omega,by omega,by omega,by intro; exfalso; omega⟩
  let t := port (small k r) b o
  have g : t < 4 := port_lt ..
  obtain ⟨l,r',x,y,_,low⟩ := (A.link b o).sites m
  have d : site k T r 0 ≤ A.origin t := by
    rcases Nat.eq_zero_or_pos t with e|e
    · rw [e,A.aligned]
    rw [← A.aligned]
    exact (A.increasing e g).le
  have e : site k T r t ≤ site k T r 3 := by
    rcases eq_or_lt_of_le (show t ≤ 3 by omega) with e|e
    · rw [e]
    have := A.spacing e (by decide)
    omega
  change A.origin t ≤ z.1 at l
  change z.1 ≤ site k T r t at r'
  change z.2 ≤ level k T r-2 at y
  refine ⟨by omega,by omega,x,by omega,fun q => ⟨o,low ?_⟩⟩
  simp only [link,fan]
  omega

include A B

theorem vertical_gap (e : r < s) : level k T s+20*T ≤ level k T r := by
  have := A.scale
  have a := (nesting_height e B.valid).2.1
  have t : (height k s : ℤ)+1 ≤ height k r := by omega
  unfold level
  simpa only [mul_add,mul_one] using
    mul_le_mul_of_nonneg_left t (show 0 ≤ 20*T by omega)

theorem outside (e : r < s) (a : t < 4) :
    site k T r t < site k T s 0-T ∨ site k T s 3+T < site k T r t := by
  have u := A.scale
  have b : slot k r t < slot k s 0 ∨ slot k s 3 < slot k r t := by
    rcases spans e B.valid with p|⟨p,q⟩
    · left
      rcases eq_or_lt_of_le (show t ≤ 3 by omega) with y|y
      · rwa [y]
      exact (ordered A.valid y (by decide)).trans p
    rcases lt_or_ge t 2 with y|y
    · left
      rcases eq_or_lt_of_le (show t ≤ 1 by omega) with d|d
      · rwa [d]
      exact (ordered A.valid d (by decide)).trans p
    right
    rcases eq_or_lt_of_le y with d|d
    · rwa [← d]
    exact q.trans (ordered A.valid d a)
  unfold site
  rcases b with p|p <;> have := pitch (show 0 < T by omega) p <;> omega

theorem separate (e : r < s) (x : (A.draw b).visits z) (y : (B.draw c).visits z) : False := by
  have := A.scale
  have := A.vertical_gap B e
  obtain ⟨l,r',_,v,_⟩ := B.footprint y
  obtain ⟨o,eq⟩ := (A.footprint x).2.2.2.2 (by omega)
  have := A.outside B e (port_lt (small k r) b o)
  omega

end TriAPX.Slots.Mount
