module

public import CubicHP.PairedTurns

/-! A frame at the three H's immediately after letter index a.
    All applications of the total coordinate accessor to word letters
    carry in-range witnesses from At. -/
@[expose] public section
namespace CubicHP
open Letter Spell

namespace Fold
variable {w : Word} {f : Fold w} {a b i j : ℕ}

def pt (f : Fold w) (i : ℕ) := if h : i < w.length then f.pos ⟨i,h⟩ else 0

theorem pt_eq (f : Fold w) {i : Idx w} {k : ℕ} (e : i.val = k) :
    f.pt k = f.pos i := by subst k; simp [pt,i.isLt]

def lo (f : Fold w) (a : ℕ) := f.pt (a+1)
def hi (f : Fold w) (a : ℕ) := f.pt (a+3)
def axis (f : Fold w) (a : ℕ) := f.hi a - f.pt (a+2)

structure Pose (f : Fold w) (a : ℕ) : Prop where
  start : f.Three (f.hi a) (f.axis a)
  stop : f.Three (f.lo a) (-f.axis a)
  back_eq : back (f.hi a) (f.axis a) = f.lo a

theorem Pose.front (p : f.Pose a) : back (f.lo a) (-f.axis a) = f.hi a := by
  rw [← p.back_eq,back_back]

def Safe (f : Fold w) (a b : ℕ) :=
  ∀ i : Idx w, a ≤ i.val → i.val ≤ b+3 → f.Ready 50 (f.pos i)

theorem Safe.sub (p : f.Safe a b) (l : a ≤ i := by omega) (r : j ≤ b := by omega) :
    f.Safe i j := fun _ x y => p _ (by omega) (by omega)

theorem alternatives_at {k z : Idx w} {q : ℕ} {n : Site}
    (s : Syntax w) (p : f.Three (f.pos k) n) (c : f.Ready 50 (f.pos k))
    (t : Tip k) (h : Reading k q z) :
    f.Alternatives (f.pos k) n (f.pos z) q := by
  obtain ⟨v,a,b⟩ := alternatives s t h c
  rw [p.1.unique a.1 s (c.clean.here p.1.occ)]
  exact b

end Fold
namespace Spell
open Fold
variable {w : Word} {f : Fold w} {a b q : ℕ} {ds : List ℕ}

theorem At.pose (h : At w a ds) (s : Syntax w) (c : f.Safe a a) : f.Pose a := by
  obtain ⟨v,e⟩ := h.front
  have l : Hot w (a+1) := by rw [← hot_drop w a 1,e]; simp
  have m : Hot w (a+2) := by rw [← hot_drop w a 2,e]; simp
  have r : Hot w (a+3) := by rw [← hot_drop w a 3,e]; simp
  obtain ⟨j,ej,mj⟩ := middle_of_three l m r
  obtain ⟨i,k,ij,jk⟩ := s.capped.neighbors mj.1
  have ei : i.val = a+1 := by omega
  have ek : k.val = a+3 := by omega
  have ne : i ≠ k := by intro e; subst i; omega
  have cl : f.Clean 3 (f.pos j) := (c j (by omega) (by omega)).clean.weaken
  have dir := middle_straight s mj cl (.inl jk) (.inr ij) ne
  have fl := radial s mj cl (.inr ij)
  rw [dir] at fl
  have fr := radial s mj cl (.inl jk)
  let n := f.pos k - f.pos j
  have mid : f.pos k + -n = f.pos j := by unfold n; abel
  have left : f.pos j + -n = f.pos i := by rw [← dir, add_sub_cancel]
  have t : f.Three (f.pos k) n := by
    refine ⟨fr,?_,?_⟩
    · rw [mid,occupied_pos]
      exact mj.1
    · rw [mid,left]
      exact fl
  have eq : back (f.pos k) n = f.pos i := by rw [back,mid,left]
  have a1 : f.lo a = f.pos i := f.pt_eq ei
  have a2 : f.hi a = f.pos k := f.pt_eq ek
  have a3 : f.axis a = n := by rw [axis,a2,f.pt_eq ej]
  refine ⟨by rw [a2,a3]; exact t,?_,by rw [a1,a2,a3]; exact eq⟩
  rw [a1,a3,← eq]
  exact t.reverse

structure LinkAt (f : Fold w) (a b q : ℕ) : Prop where
  before : f.Pose a
  after : f.Pose b
  outwards : f.Alternatives (f.hi a) (f.axis a) (f.lo b) q
  inwards : f.Alternatives (f.lo b) (-f.axis b) (f.hi a) q
  l : f.Ready 50 (f.hi a)
  r : f.Ready 50 (f.lo b)

theorem At.link (h : At w a (q::ds)) (s : Syntax w) (c : f.Safe a (a+(6+5*q))) :
    LinkAt f a (a+(6+5*q)) q := by
  obtain ⟨i,j,ei,ej,ti,tj,p,r⟩ := h.read
  have l := h.pose s c.sub
  have d := h.tail.pose s c.sub
  have left := l.start
  have right := d.stop
  have x : f.hi a = f.pos i := f.pt_eq ei
  have y : f.lo (a+(6+5*q)) = f.pos j := f.pt_eq ej
  rw [x] at left
  rw [y] at right
  have u := c i (by omega) (by omega)
  have v := c j (by omega) (by omega)
  refine ⟨l,d,?_,?_,by rw [x]; exact u,by rw [y]; exact v⟩
  · rw [x,y]
    exact alternatives_at s left u ti p
  · rw [x,y]
    exact alternatives_at s right v tj r

theorem LinkAt.turn (h : LinkAt f a b 1) (s : Syntax w) :
    f.Fork (f.hi a) (f.axis a) (f.lo b) (-f.axis b) := by
  rcases h.outwards.2.1 rfl with ⟨w1,eq,endq⟩|⟨endq,side⟩
  · have e := h.after.stop.1.unique endq.1 s (h.r.clean.here endq.1.occ)
    rcases h.inwards.2.1 rfl with j|⟨z,_⟩
    · exact .inl ⟨e,eq,⟨w1,h.l.clean.weaken⟩,j.1,h.r.clean.weaken⟩
    · have a' := h.before.start.1.unique z.1 s (h.l.clean.here z.1.occ)
      exact (dir_ne_neg h.before.start.1.unit (a'.trans e)).elim
  · have e := h.after.stop.1.unique endq.1 s (h.r.clean.here endq.1.occ)
    exact .inr ⟨⟨e,side⟩,h.l.clean.weaken,h.r.clean.weaken⟩

end Spell
end CubicHP
