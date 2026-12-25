module

public import HP3D.Requests

/-! Recover an individual claimant from the footprint of an
assembled patch. Pairing never introduces an unassigned token. -/
@[expose] public section
namespace HP3D.Lower.Patch
open Grid FccHP Finset
open scoped Classical
noncomputable section

open Tier Mode Job
namespace Line

variable {w : Line} {i : ℕ} {p : Path} {t : Token}

theorem together (v : linear p) (d : w.deniedAt i) (u : w.used i = false)
    (e : t ∈ (double (Scan.gap w.a (i+1))).uses) :
    ∃ j ≤ w.n, w.owner j = i ∧ w.Wants p j (offset (p i) t) := by
  obtain ⟨l,m,n⟩ := denied_info d
  have k : i < w.a.length := by omega
  have r : i+1 < w.n := l
  have g := (at_pair d u).1
  have f : w.mode i = stay := of_decide_eq_true ((Bool.and_eq_true _ _).mp d).2
  have o : w.owner (i+1) = i := by simp [owner,g]
  have x {z : Tier} (e : z ≠ center) :
      ∃ j ≤ w.n, w.owner j = i ∧ w.Wants p j (p i,z) :=
    ⟨i,by omega,by simp [owner,u],.main (by omega) e
      ⟨by simp [Scan.gap,k]; omega,.inr (by simp [f]),.inr (.inr (by simpa [Scan.gap,k]))⟩⟩
  have y {z : Tier} (e : z ≠ center) :
      ∃ j ≤ w.n, w.owner j = i ∧ w.Wants p j (p i+(1,0),z) := by
    rw [← v]
    exact ⟨_,r.le,o,.main r e ⟨by simpa [Scan.gap,l],.inl g,.inr (.inl g)⟩⟩
  have j : t = (0,center) ∨ t ∈ full 0 ++ full (1,0) := by
    unfold double at e
    split at e
    · simpa [Duo.uses] using e
    exact .inr e
  simp [full] at j
  rcases j with rfl|rfl|rfl|rfl|rfl <;> simp only [offset,add_zero]
  · have b := Wants.station (w:=w) (p:=p) r.le
    rw [v,add_assoc,show ((1,0):Pos)+(-1,0) = 0 by decide,add_zero] at b
    exact ⟨_,r.le,o,b⟩
  · exact x (by decide)
  · exact x (by decide)
  · exact y (by decide)
  exact y (by decide)

theorem regroup (v : linear p) (l : i ≤ w.n) (e : (w.job i).has (p i) t) :
    ∃ j ≤ w.n, w.owner j = i ∧ w.Wants p j t := by
  obtain ⟨q,b,rfl⟩ := e
  unfold job at b
  split at b
  · contradiction
  next h =>
    have u : w.used i = false := by simpa using h
    have o : w.owner i = i := by simp [owner,u]
    have k : ∃ j ≤ w.n, w.owner j = i ∧ w.Wants p j (p i+(-1,0),center) :=
      ⟨i,l,o,.station l⟩
    split at b
    · simp only [stock,List.mem_singleton] at b
      subst q; exact k
    next t =>
      split at b
      next d =>
        simp only [stock,List.mem_append,List.mem_singleton] at b
        rcases b with rfl|b
        · exact k
        exact together v d u b
      next d =>
        simp only [stock,List.mem_append,List.mem_singleton] at b
        rcases b with rfl|b
        · exact k
        exact ⟨i,l,o,alone (by omega) d b⟩

theorem main_pos {z : Tier} (l : i < w.n) (s : w.localUse i z) :
    ∃ k : i < (requests w.a w.m).length, 0 < (requests w.a w.m)[i] := by
  have k : i < w.a.length := l
  have p := s.1
  simp [Scan.gap,k] at p
  refine ⟨by simpa,?_⟩
  rw [requests_get]
  split <;> omega

end Line
end
end HP3D.Lower.Patch
