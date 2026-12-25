module

public import FccHP.Grid

/-! Signed row traces on a paired component and the two face heights
in a common frame. -/
@[expose] public section
namespace FccHP.Fold

variable {w : Word} {f : Fold w} {x y d v p q : Site} {N R T : ℕ} {z j i : ℤ}

def rise (f : Fold w) (d p y : Site) (z : ℤ) : ℤ :=
  if 0 ≤ z then -(f.ticks d p y false z.toNat : ℤ)
  else (f.ticks d (d-p) y true (-z).toNat : ℤ)

theorem rise_zero (f : Fold w) (d p y : Site) : f.rise d p y 0 = 0 := by
  simp [rise,ticks]

theorem rise_pos (f : Fold w) (d p y : Site) (k : ℕ) :
    f.rise d p y k = -(f.ticks d p y false k : ℤ) := by simp [rise]

theorem rise_neg (f : Fold w) (d p y : Site) (k : ℕ) :
    f.rise d p y (-(k : ℤ)) = (f.ticks d (d-p) y true k : ℤ) := by
  cases k with
  | zero => simp [rise,ticks]
  | succ k => rw [rise,ite_eq_right (by omega),neg_neg,Int.toNat_natCast]

theorem rise_slope (f : Fold w) (d p y : Site) : Slope (f.rise d p y) := by
  intro z
  by_cases h : 0 ≤ z
  · let k := z.toNat
    have e : z = (k : ℤ) := (Int.toNat_of_nonneg h).symm
    have l := f.bit_bound p (f.trace d p y k) false
    rw [e,← Nat.cast_succ,rise_pos,rise_pos,ticks]
    omega
  · let k := (-(z+1)).toNat
    have e : z+1 = -(k : ℤ) := by dsimp [k]; omega
    have e' : z = -((k+1 : ℕ) : ℤ) := by omega
    have l := f.bit_bound (d-p) (f.trace d (d-p) y k) true
    rw [e,e',rise_neg,rise_neg,ticks]
    omega

theorem Uniform.sweep {B : Finset Site} (u : f.Uniform B y d) (b : Frame d v p q)
    (by' : y ∈ f.black) (margin : box (N+(N+2)) y ⊆ B)
    (sz : Small N z) (sj : Small N j) :
    f.Exit d (y + z • p + f.rise d p y z • d + j • v) := by
  have lane : Lane d p := ⟨b.normal,b.up,b.shifted⟩
  obtain ⟨s,h,k,le,e⟩ : ∃ s, Lane d s ∧ ∃ k ≤ N,
      y + z • p + f.rise d p y z • d = f.trace d s y k := by
    unfold Small at sz
    by_cases m : 0 ≤ z
    · let k := z.toNat
      refine ⟨p,lane,k,by dsimp [k]; omega,?_⟩
      have a : z = (k : ℤ) := (Int.toNat_of_nonneg m).symm
      rw [a,rise_pos,trace_eq,neg_zsmul,sub_eq_add_neg]
    · let k := (-z).toNat
      refine ⟨_,lane.reverse,k,by dsimp [k]; omega,?_⟩
      have a : z = -(k : ℤ) := by dsimp [k]; omega
      rw [a,rise_neg,trace_rev,neg_zsmul]
      abel
  rw [e]
  obtain ⟨m,r⟩ := u.follow (n := k) h (.start (margin (box_refl _ _))) by'
    (fun _ a => margin (box_mono a (by omega)))
  have pad : box (N+2) (f.trace d s y k) ⊆ B :=
    fun _ a => margin (box_mono (box_add (f.trace_box h _ _) a) (by omega))
  unfold Small at sj
  by_cases sign : 0 ≤ j
  · rw [show j • v = j.toNat • v by rw [← natCast_zsmul,Int.toNat_of_nonneg sign]]
    obtain ⟨black,reach⟩ := u.run (n := j.toNat) b r m (fun _ a => pad (box_mono a (by omega)))
    exact (u.pair _ reach).exit black
  · rw [show j • v = (-j).toNat • (-v) by
      rw [← natCast_zsmul,Int.toNat_of_nonneg (by omega),neg_zsmul,zsmul_neg,neg_neg]]
    obtain ⟨black,reach⟩ := u.run (n := (-j).toNat) b.reverse r m
      (fun _ a => pad (box_mono a (by omega)))
    exact (u.pair _ reach).exit black

theorem Region.face (a : f.Region R T d x) (b : Frame d v p q)
    (room : 3*N+3 ≤ R) (k : Small 2 i) (l : f.Exit d (x+i • d)) :
    ∃ u : ℤ → ℤ, u 0 = i ∧ Slope u ∧ ∀ z j : ℤ, Small N z → Small N j →
      f.Exit d (grid x d v p z j (u z)) := by
  have near := zalong b.normal x k
  have h := a.uniform (box_mono near (by omega)) l
  refine ⟨fun t => i+f.rise d p (x+i • d) t,by dsimp; rw [rise_zero,add_zero],(f.rise_slope d p (x+i • d)).add_const i,?_⟩
  intro t r m g
  have w' := h.sweep b l.1 (fun _ e => box_mono (box_add near e) (by have := a.le; omega)) m g
  dsimp only [grid]
  rw [add_zsmul]
  convert w' using 1
  abel

theorem Region.lower_face (a : f.Region R T d x) (b : Frame d v p q)
    (room : 3*N+3 ≤ R) (k : Small 2 i) (l : f.Exit (-d) (x+i • d)) :
    ∃ u : ℤ → ℤ, u 0 = i ∧ Slope u ∧ ∀ z j : ℤ, Small N z → Small N j →
      f.Exit (-d) (grid x d v p z j (u z)) := by
  obtain ⟨h,eq,s,e⟩ := a.flip.face b.invert room (i := -i) (by unfold Small at *; omega)
    (by rw [neg_zsmul,zsmul_neg,neg_neg]; exact l)
  refine ⟨fun z => 0-z-h z,by dsimp; omega,s.dual 0,?_⟩
  intro t r m g
  have w' := e t r m g
  dsimp only [grid] at w' ⊢
  rw [zsmul_sub,zsmul_neg] at w'
  rw [sub_zsmul,sub_zsmul,zero_zsmul]
  convert w' using 1
  abel

end FccHP.Fold
