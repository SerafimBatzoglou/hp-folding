module

public import HP3D.Patched

/-! Relatively addressed events on a finite sheet. Distinct face-height keys use independent offsets. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

def sees (f : Test) (z : Scene) := z.s.lookup f z.a z.r z.i.1 z.i.2 = true

structure Query where
  atMove : Move
  test : Test

namespace Query
def key (q : Query) := (q.atMove.flip,q.atMove.dz)
def site (i : Ix) (q : Query) : Probe := (q.atMove.here i,q.test)
def asks (q : Query) (z : Scene) := sees q.test (q.atMove.go z)
def occurs (l : List Query) (z : Scene) := ∀ q ∈ l, asks q z
def rate (r : Test → ℝ) (b : Bool) (q : Query) := r (oriented (q.atMove.scan b) q.test)
def weight (l : List Query) (r : Test → ℝ) (b : Bool) := (l.map (rate r b)).prod
def margin (l : List Query) := (l.map (fun q => q.atMove.radius)).sum + 2
def ready (l : List Query) (t : Sample) := ∀ q ∈ l, ∀ b, t.Good (oriented b q.test)
def free (l : List Query) := (l.map key).Nodup

variable {z : Scene} {q p : Query} {l : List Query}

theorem separation (h : inside q.atMove.radius z) (g : inside p.atMove.radius z)
    (v : key q ≠ key p) : Probe.row (site z.i q) ≠ Probe.row (site z.i p) := by
  intro e
  change (q.atMove.here z.i).1 = (p.atMove.here z.i).1 at e
  obtain ⟨a,b,_⟩ := q.atMove.info h
  obtain ⟨c,d,_⟩ := p.atMove.info g
  rw [e,c] at a
  rw [e,d] at b
  apply v
  apply Prod.ext
  · change q.atMove.flip = p.atMove.flip
    unfold Move.faceAt at a
    split_ifs at a <;> simp_all only [Bool.not_eq_true] <;> omega
  change q.atMove.dz = p.atMove.dz
  unfold Move.heightAt axis at b
  split at b <;> omega

theorem reach (h : inside (margin l) z) (a : q ∈ l) : inside (q.atMove.radius+2) z := by
  apply shrink _ h
  unfold margin
  apply Nat.add_le_add_right
  exact List.single_le_sum (fun x _ => Nat.zero_le x) q.atMove.radius
    (show q.atMove.radius ∈ l.map (fun x => x.atMove.radius) from List.mem_map.mpr ⟨q,a,rfl⟩)

theorem look (h : inside (margin l) z) (a : q ∈ l) : inside q.atMove.radius z :=
  shrink (by omega) (reach h a)

theorem distinct (h : inside (margin l) z) (v : free l) :
    ((l.map (site z.i)).map Probe.row).Nodup := by
  unfold free List.Nodup at v
  rw [List.pairwise_map] at v
  rw [List.map_map,List.Nodup,List.pairwise_map]
  exact v.imp_of_mem fun a b e => separation (look h a) (look h b) e

theorem realize (t : Sample) (h : 6 ≤ t.n) (i : Ix) (d : t.Shifts) (u : List Query) :
    flag (occurs u) (t.scene h d i) = Probe.prod (Probe.seen t h d) (u.map (site i)) := by
  induction u with
  | nil => simp [flag,occurs]
  | cons q l ih =>
    rw [List.map_cons,Probe.prod_cons,← ih]
    have e : occurs (q::l) (t.scene h d i) ↔
        asks q (t.scene h d i) ∧ occurs l (t.scene h d i) := by simp [occurs]
    have y : Probe.seen t h d (site i q) =
        if asks q (t.scene h d i) then 1 else 0 := by
      unfold Probe.seen unitR asks sees
      split_ifs <;> first | rfl | contradiction
    simp only [flag,e,y]
    by_cases u : asks q (t.scene h d i) <;> simp [u]

theorem priced (h : inside (margin l) z) (r : Test → ℝ) :
    Probe.prod (Probe.price r) (l.map (site z.i)) = weight l r (odd z.i.1) := by
  rw [Probe.prod,List.map_map,weight]
  congr 1
  apply List.map_congr_left
  intro q a
  change r (oriented (odd (q.atMove.here z.i).1) q.test) = _
  rw [q.atMove.parity (look h a)]
  rfl

end Query
end Scene
end
end HP3D.Profile
