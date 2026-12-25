module

public import HP3D.TubeSplit

/-! The six-line tube for an odd number of designated H positions. In the unbalanced case use just the first bead of the longer tail as a tip. -/
@[expose] public section
namespace HP3D.Profile.Runs.Returns
open Finset Filter Topology
open scoped Classical


namespace Tube
open Grid Lower FccHP

def Paid (τ : ℕ → Prop) (x x' : ℤ) (f g : Bool) (n k : ℕ) :=
  Painted τ (cage x x') (base x 1 f) (base x' 1 g) n (12+10*k) k

variable {x x' : ℤ} {a b n k : ℕ} {τ : ℕ → Prop} {f g : Bool} {l : List Block}

theorem Paid.back (h : Paid (fun i => τ (n-i)) x' x g f n k) : Paid τ x x' f g n k := by
  have e : cage x' x = cage x x' := by unfold cage; simp only [or_comm]
  rw [Paid,e] at h
  exact h.flip (fun _ _ => id)

theorem overhang (d : beside x x') (h : Good l) (s : Supports τ a l)
    (len : n=a+Lower.span (gaps l)+b) (ne : l ≠ [])
    (over : ((root b g).endAt (backwards l)).y < (root a f).y) :
    Paid τ x x' f g n (l.length-1) := by
  cases l with
  | nil => contradiction
  | cons r l =>
    obtain ⟨_,pos,ok⟩ := Good.split (p:=[]) (r:=r) (q:=l) h
    have t := Supports.last (p:=[r]) (q:=l) s len
    have e := build x' g ok t
    rw [backwards_cons,Level.endAt,List.foldl_append,List.foldl_cons,List.foldl_nil] at over
    have high := Level.grows (r:=r.swap) ((root b g).endAt (backwards l)) pos.2
    have low := e.high
    have room : Room (root 0 f) ((root b g).endAt (backwards l)) (a+r.1+r.2+2) := by
      refine ⟨by simpa [root] using low,.inl ?_⟩
      change (((root b g).endAt (backwards l)).add r.swap).y < (1:ℤ)+a at over
      change ((root b g).endAt (backwards l)).y < _ at high
      simp only [root] at high over ⊢
      omega
    have u := unite d (stub x f τ) e (n:=n) (by
      have w := block_span [] r l
      rw [List.nil_append,show Lower.span (gaps []) = 0 by rfl] at w
      omega) (.inl room)
    simpa only [Paid,List.length_cons,Nat.add_sub_cancel,backwards_length,zero_add] using u

theorem odd (d : beside x x') (h : Good l) (s : Supports τ a l)
    (len : n=a+Lower.span (gaps l)+b) (ne : l ≠ []) (f g : Bool) :
    Paid τ x x' f g n (l.length-1) := by
  rcases lt_or_ge ((root b g).endAt (backwards l)).y (root a f).y with u|u
  · exact overhang d h s len ne u
  rcases lt_or_ge ((root a f).endAt l).y (root b g).y with v|v
  · have w := overhang (n:=n) (f:=g) (g:=f) (Or.symm d) h.back (s.turn len) (b:=a)
      (by rw [gaps_backwards,span_rev]; omega)
      (by simp [backwards,ne]) (by rwa [backwards_backwards])
    rw [backwards_length] at w
    exact w.back
  obtain ⟨p,r,q,rfl,m⟩ := turning _ _ l ne u v
  obtain ⟨lp,pos,rq⟩ := h.split
  have z : Supports (fun i => τ (n-i)) b (backwards q) := by
    rw [← List.singleton_append,← List.append_assoc] at s len
    exact s.last len
  have t := unite d (build x f lp s.take) (build x' g rq z) (n:=n) (by
    rw [block_span] at len
    omega) (m.room pos)
  simpa only [Paid,List.length_append,List.length_cons,backwards_length,← Nat.add_assoc,
    Nat.add_sub_cancel] using t

theorem ladder_paid (d : beside x x') (a : 0 < n) (f : Bool) (τ : ℕ → Prop) :
    Paid τ x x' f f n 0 := by
  refine blank _ ((ladder d 1 (railZ f) _ a).mono ?_ (by decide))
  have z : -2 ≤ railZ f ∧ railZ f ≤ 0 := by cases f <;> decide
  rintro p (⟨e,g,r⟩|⟨e,g,r⟩)
  · exact ⟨.inl e,r.symm ▸ z.1,r.symm ▸ z.2,g⟩
  exact ⟨.inr e,r.symm ▸ z.1,r.symm ▸ z.2,g⟩

end Tube

end HP3D.Profile.Runs.Returns
