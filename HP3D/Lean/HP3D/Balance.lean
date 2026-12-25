module

public import HP3D.Corners

/-! Assign each transfer to its black endpoint. Only mixed edges
with balanced tetrahedra on both sides can have nonzero transfer. -/
@[expose] public section
namespace HP3D.Upper
open FccHP Check

variable {w : Word} (f : Fold w)

def label (u v a b : Site) :=
  9*costly f u + 3*outerMarks f u a v b + outerMarks f u b v a

theorem label_spec (u v a b : Site) :
    label f u v a b < 18 ∧ label f u v a b / 9 = costly f u ∧
    label f u v a b / 3 % 3 = outerMarks f u a v b ∧
    label f u v a b % 3 = outerMarks f u b v a := by
  have := costly_lt f u
  have := outer_lt f u a v b
  have := outer_lt f u b v a
  unfold label
  omega

def paired (u v a b : Site) :=
  priceB (tone f u) (mixedCode f u a v b) (mixedCode f u b v a) (label f u v a b)

theorem paired_swap (u v a b : Site) : paired f u v a b = paired f u v b a := by
  have t := b_perm
  simp only [every_spec,decide_eq_true_eq] at t
  have e := t _ (tone_lt f u) _ (mixed_lt f u a v b) _ (mixed_lt f u b v a)
    _ (costly_lt f u) _ (outer_lt f u a v b) _ (outer_lt f u b v a)
  exact congrArg (fun n : ℕ => (n : ℤ) - 2048) e

def cornerB (u v a b : Site) : ℤ :=
  if tone f u + tone f v + tone f a + tone f b = 2 then
    if tone f u = tone f v then paired f u v a b
    else if tone f u = tone f a then paired f u a v b
    else paired f u b v a
  else 0

def send (u v a b : Site) : ℤ :=
  if tone f u = 1 ∧ tone f v = 0 ∧ tone f a + tone f b = 1 then
    priceE (mixedCode f u v a b)
      (costly f u) (mark f u a + mark f u b) (outerMarks f u v a b)
      (costly f v) (mark f v a + mark f v b) (outerMarks f v u a b)
  else 0

theorem send_sym (u v a b : Site) : send f u v a b = send f u v b a := by
  unfold send
  rw [Nat.add_comm (tone f a),mixed_sym f u v a b,outer_sym f u v a b,outer_sym f v u a b,
    Nat.add_comm (mark f u a),Nat.add_comm (mark f v a)]

theorem send_pair {u v a b : Site} (hu : tone f u = 1) (hv : tone f v = 0)
    (ha : tone f a = 1) (hb : tone f b = 0) :
    send f u v a b =
    priceE (mixedCode f u v a b) (costly f u) (mark f u b) (outerMarks f u v a b)
      (costly f v) (mark f a v) (outerMarks f v u a b) := by
  simp [send,hu,hv,ha,hb,mark_zero f (hu.trans ha.symm),mark_zero f (hv.trans hb.symm),
    mark_rev f v a]

theorem balanced {u v a b : Site} (hu : tone f u = 1) (hv : tone f v = 1)
    (ha : tone f a = 0) (hb : tone f b = 0) :
    send f u a v b + send f u b v a + send f v a u b + send f v b u a ≤
      paired f u v a b + paired f v u a b + paired f a b u v + paired f b a u v := by
  obtain ⟨lx,xx,xy,xz⟩ := label_spec f u v a b
  obtain ⟨ly,yx,yy,yz⟩ := label_spec f v u a b
  obtain ⟨lz,zx,zy,zz⟩ := label_spec f a b u v
  obtain ⟨lw,wx,wy,wz⟩ := label_spec f b a u v
  have h := b_nonneg (mixed_lt f u a v b) (mixed_lt f u b v a) (mixed_lt f v a u b)
    (mixed_lt f v b u a) lx ly lz lw
  simp only [xx,xy,xz,yx,yy,yz,zx,zy,zz,wx,wy,wz,mixed_mark,
    mixed_rev f hu ha, mixed_rev f hu hb, mixed_rev f hv ha, mixed_rev f hv hb] at h
  rw [send_pair f hu ha hv hb,send_pair f hu hb hv ha,send_pair f hv ha hu hb,send_pair f hv hb hu ha]
  unfold paired
  rw [hu,hv,ha,hb,outer_sym f a u v b,outer_sym f a v u b,outer_sym f b u v a,outer_sym f b v u a,
      mixed_sym f a u b v,mixed_sym f a v b u,mixed_sym f b u a v,mixed_sym f b v a u]
  exact h

theorem send_anti (u v a b : Site) :
    send f u v (u+v-a) (u+v-b) = -send f u v a b := by
  by_cases hu : tone f u = 1
  · by_cases hv : tone f v = 0
    · have e : mixedCode f u v a b = 2 ↔ across f u v a b = 1 ∧ mark f u v = 0 := by
        simp only [mixedCode,hu,one_ne_zero,↓reduceIte]
        have := mark_lt f u v
        omega
      have r : mixedCode f u v (u+v-a) (u+v-b) = 2 ↔
          tone f a + tone f b = 1 ∧ mark f u v = 0 := by
        simp only [mixedCode,across,hu,one_ne_zero,↓reduceIte,sub_sub_cancel]
        have := mark_lt f u v
        omega
      have t : tone f (u+v-a) + tone f (u+v-b) = across f u v a b := rfl
      simp only [send,hu,hv,true_and,t,priceE,eRaw,e,r,outerMarks,add_comm v u,sub_sub_cancel]
      by_cases i : tone f a + tone f b = 1 <;> by_cases j : across f u v a b = 1 <;>
        by_cases k : mark f u v = 0 <;> simp [i,j,k]
    · simp [send,hv]
  · simp [send,hu]

theorem symB (u v a b : Site) :
    cornerB f u v a b = cornerB f u a v b ∧
    cornerB f u v a b = cornerB f u v b a := by
  have := tone_lt f u
  have := tone_lt f v
  have := tone_lt f a
  have := tone_lt f b
  unfold cornerB
  rw [show tone f u + tone f a + tone f v + tone f b =
        tone f u + tone f v + tone f a + tone f b by omega,
      show tone f u + tone f v + tone f b + tone f a =
        tone f u + tone f v + tone f a + tone f b by omega]
  split
  · by_cases i : tone f u = tone f v
    · simp [i,show tone f v ≠ tone f a by omega,paired_swap f u v a b]
    by_cases j : tone f u = tone f a
    · simp [j,show tone f a ≠ tone f v by omega,show tone f a ≠ tone f b by omega]
    simp [show tone f b ≠ tone f v by omega,show tone f b ≠ tone f a by omega,
      show tone f u = tone f b by omega,paired_swap f u b v a]
  · simp

def netB (u v a b : Site) :=
  cornerB f u v a b - (send f u v a b + send f u a v b + send f u b v a)

theorem symNet (u v a b : Site) :
    netB f u v a b = netB f u a v b ∧ netB f u v a b = netB f u v b a := by
  unfold netB
  rw [← (symB f u v a b).1,← (symB f u v a b).2,send_sym f u b a v,send_sym f u v b a]
  omega

def cell (u v a b : Site) :=
  netB f u v a b + netB f v u a b + netB f a u v b + netB f b u v a

private theorem swap1 (u v a b : Site) : cell f u v a b = cell f v u a b := by
  unfold cell
  rw [(symNet f a u v b).1,(symNet f b u v a).1]
  omega

private theorem swap2 (u v a b : Site) : cell f u v a b = cell f u a v b := by
  unfold cell
  rw [(symNet f u v a b).1,(symNet f b u v a).2]
  omega

private theorem swap3 (u v a b : Site) : cell f u v a b = cell f u v b a := by
  unfold cell
  rw [(symNet f u v a b).2,(symNet f v u a b).2]
  omega

private theorem normalized {u v a b : Site} (hu : tone f u = 1) (hv : tone f v = 1)
    (ha : tone f a = 0) (hb : tone f b = 0) : 0 ≤ cell f u v a b := by
  have h := balanced f hu hv ha hb
  have n (x y z t : Site) (hx : tone f x = 0) : send f x y z t = 0 := by simp [send,hx]
  have p (x y z t : Site) (hy : tone f y = 1) : send f x y z t = 0 := by simp [send,hy]
  simp [cell,netB,cornerB,hu,hv,ha,hb,n a _ _ _ ha,n b _ _ _ hb,p _ u _ _ hu,p _ v _ _ hv]
  omega

theorem offB {u v a b : Site} (h : tone f u + tone f v + tone f a + tone f b ≠ 2) :
    netB f u v a b = 0 := by
  have no (y z t : Site) (e : tone f u + tone f y + tone f z + tone f t ≠ 2) :
      send f u y z t = 0 := by
    unfold send
    split
    · omega
    · rfl
  simp [netB,cornerB,h,no v a b h,no a v b (by omega),no b v a (by omega)]

theorem fourB (u v a b : Site) : 0 ≤ cell f u v a b := by
  by_cases e : tone f u + tone f v + tone f a + tone f b = 2
  · have dich (x : Site) : tone f x = 1 ∨ tone f x = 0 := by have := tone_lt f x; omega
    rcases dich u with hu|hu <;> rcases dich v with hv|hv <;> rcases dich a with ha|ha <;>
      rcases dich b with hb|hb <;> try omega
    · exact normalized f hu hv ha hb
    · rw [swap2]; exact normalized f hu ha hv hb
    · rw [swap3,swap2]; exact normalized f hu hb hv ha
    · rw [swap1,swap2]; exact normalized f hv ha hu hb
    · rw [swap1,swap3,swap2]; exact normalized f hv hb hu ha
    · rw [swap2,swap1,swap3,swap2]; exact normalized f ha hb hu hv
  · unfold cell
    rw [offB f e,offB f (u:=v) (by omega),offB f (u:=a) (by omega),offB f (u:=b) (by omega)]
    decide

end HP3D.Upper
