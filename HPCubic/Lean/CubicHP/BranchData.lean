module

public import CubicHP.SingleTimes

/-! Classify every surviving active branch using only measurements
on the clipped schedule. -/
@[expose] public section
namespace CubicHP.Ratio
open Arm Weave
noncomputable section

namespace LocalPlan.Timing
variable {c : Timing} {z i n a b s q h r d : ℕ} {ys : Tags} {kind : Kind}

theorem Slice.alternative (f : c.Slice i a n b s q) (g : c.Good z)
    (p : 0 < h) (l : h ≤ q) (w : kind.fits (c.signed a n b) s d q h)
    (e : kind.tag h = .single r) : c.Alternative i r := by
  have u : (c.signed a n b).y s ≤ c.between i 0 := f.run (j := 0) (by omega)
  have v : s+0+1 < (c.signed a n b).len := by
    unfold signed
    rw [f.small.len]
    have := f.stop
    omega
  cases kind <;> simp only [Kind.tag,Kind.gross,Tag.single.injEq,Kind.fits] at e w
  · rw [show r = 2*h by omega]
    exact .tip p (f.pool g l w.2)
  · rw [show r = 2*h-1 by omega]
    exact .plain p (f.pool g l w.2)
  · obtain ⟨rfl,_,t⟩ := w
    rw [show r = 2*2+1 by omega]
    exact .extra (h := 2) le_rfl (by decide) (f.pool g l t)
  · obtain ⟨rfl,_,t⟩ := w
    rw [show r = 2*3+1 by omega]
    exact .extra (h := 3) (by decide) (by decide) (f.pool g l t)
  · rw [show r = 2*h+1 by omega]
    obtain ⟨_,low,high,_,m⟩ := w
    exact .extra (by omega) high (f.pool g l m)
  · obtain ⟨rfl,k,t,m⟩ := w
    rw [show r = 2*h+1 by omega]
    exact .coupled p k (t.trans u) (f.pooled g m)
  · obtain ⟨rfl,k,t,m⟩ := w
    rw [show r = 2*h+2 by omega]
    refine .boost p k ?_ (f.pooled g m)
    rcases t with t|⟨t,d⟩
    · exact .inl (t.trans u)
    have y := f.internal g (j := 0) v t.ge
    exact .inr ⟨y.1.symm.trans t,mt y.2.mpr d⟩
  · obtain ⟨rfl,k,t,d,m⟩ := w
    have y := f.internal g (j := 0) v t.ge
    rw [show r = 2*h+2 by omega]
    exact .unit p k (y.1.symm.trans t) (y.2.mp d) (f.pooled g m)
  · obtain ⟨_,eq,t⟩ := w
    have := f.right
    rw [show r = 8 by omega]
    exact .eight (by omega) (f.eight g eq t)
  · contradiction
  contradiction

theorem Good.alternative (g : c.Good z) (u : i+1 < c.count) (e : c.kept ys i = .single r) :
    c.Alternative i r := by
  obtain ⟨m,_,_⟩ := g.single u e
  obtain ⟨a,n,b,s,d,q,h,k,x,y,v,t,l,f,p,hp,hq,_,w,j⟩ := m
  have real : c.source (i+1) < c.raw.length := by
    by_contra! bad
    have := (g.tail_guard u bad).1
    rw [(g.surviving u e (by simp)).1] at this
    contradiction
  have slice : c.Slice i a n b s q := ⟨u,real,x,y,v,t,l,f,p⟩
  exact slice.alternative g hp hq w j

/-- Specification used by the single and double geometry proofs. -/
inductive Request (c : Timing) (i : ℕ) : Tag → Prop where
  | single {r : ℕ} : c.Alternative i r → r ≤ 62 → (i%4 = 2 ∨ r ≤ 8) →
      c.site (i+1) < c.limit → c.clock (i+1) = c.time (c.site (i+1)) →
      Request c i (.single r)
  | double {h : ℕ} {cheap : Bool} : i%4 = 2 → 4 ≤ c.height i h →
      Samples (c.observed i) (c.gap i) (c.height i h+2) (c.height i h+4)
        (c.earlyTime i) (c.lateTime i (c.height i h+4)) →
      Request c i (.double h cheap)

theorem Good.request (g : c.Good z) (u : i+1 < c.count) (a : (c.kept ys i).active) :
    Request c i (c.kept ys i) := by
  have fit : (c.kept ys i).Fits (i%4) := by
    rw [show c.kept ys i = Arm.read c.tags i from (Shift.alive a).2.2]
    exact Clip.fit g.safe.clipped.ready i
  cases e : c.kept ys i with
  | quiet d => rw [e] at a; contradiction
  | single r =>
    rw [e] at fit
    have y := (g.single u e).2
    exact .single (g.alternative u e) fit.1 fit.2 y.1 y.2
  | double h cheap =>
    rw [e] at fit
    exact .double fit.1 (g.double u e).1 ((g.pool u e).samples g)

def Draws (c : Timing) (b : Bool) (ys : Tags) (f : Drawing) :=
  ∀ i, i+1 < c.count → i ≠ top c.count → Request c i (c.kept ys i) →
    c.Works b ys i (f i)

theorem Good.branches (g : c.Good z) {side : Bool} {f : Drawing} (v : c.Draws side ys f) :
    c.Branches side ys f := fun i u l a => v i u l (g.request u a)

end LocalPlan.Timing

open LocalPlan

def BranchPrograms : Prop :=
  ∃ f g : Word → Drawing, Cost.BeltTime (fun w => assemble w (f w) (g w)) ∧
    Cost.Num letters (fun w => (frontTimes w).clock 0) ∧
    ∀ w, cutoff ≤ minority w →
      (frontTimes w).Draws false (back w) (f w) ∧ (backTimes w).Draws true (front w) (g w)

theorem BranchPrograms.active (p : BranchPrograms) : ActiveDrawings := by
  obtain ⟨f,g,t,d,q⟩ := p
  exact ⟨f,g,t,d,fun w h => ⟨(front_good h).branches (q w h).1,(back_good h).branches (q w h).2⟩⟩

theorem branches_suffice (mixed : BranchPrograms) (circular : CircularWalk) : Target :=
  active_suffices mixed.active circular

end
end CubicHP.Ratio
