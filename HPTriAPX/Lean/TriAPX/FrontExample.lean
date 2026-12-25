module
public import TriAPX.FrontDisks

/-! A complete test family of actual binary words. Use a polar
connector in the last sector, without anchors or local disks. -/
@[expose] public section
namespace TriAPX.Slots.Two
-- Close the two real frames with a polar path. This exercises both
-- directions on a single word, with no third-frame claims.
def bend (H : Hub) : Route where
  len := 2*H.e+1
  atTime i := (-H.e + max 0 (i-1), -H.K-min 1 i)
  nonneg := by have := H.pos; omega
  step i l u := by simp [Adj,dirs]; omega
  simple i l h j r t e := by simp only [Prod.mk.injEq] at e; omega

def cap (H : Hub) : H.Crown where
  path := bend H
  start := by simp [bend,Route.start]
  exit := by have := H.pos; simp [Route.finish,bend]; omega
  sites := by
    rintro z ⟨t,l,u,rfl⟩
    simp only [bend]
    omega
  low := by
    rintro z ⟨t,l,u,rfl⟩ x
    have := H.pos
    simp only [Route.finish,bend]
    omega

def labels : DiskLabels := ⟨0,0,1,by decide,.plain⟩
def noneHere : labels.Catalog where
  count _ := 0
  radius _ i := Fin.elim0 i
  large _ i := Fin.elim0 i

def blank (H : Hub) : Triples (Empty × Bool) where
  s := (bend H).len.toNat
  pos a := a.1.elim
  tag a := a.1.elim
  positive a := a.1.elim
  stop a := a.1.elim
  apart a := a.1.elim

def plain (H : Hub) : DiskLabels.Layout noneHere Empty where
  outer := blank H
  paired a := a.elim
  low a := a.1.elim
  start x := Fin.elim0 x.2
  rev x := Fin.elim0 x.2
  fits x := Fin.elim0 x.2
  clear a := a.1.elim
  disjoint x := Fin.elim0 x.2
  ordered h := Fin.elim0 h

def drawn (H : Hub) : (plain H).Drawing where
  path := (cap H).path
  outer := {
    length := Int.toNat_of_nonneg (bend H).nonneg
    place := fun a => a.elim
    unique := fun a => a.elim
    step := fun a => a.elim
    rev := fun a => a.elim
    first := fun a => a.elim
    last := fun a => a.elim
    trace := fun a => a.elim }
  disks := {
    offset := fun x => Fin.elim0 x.2
    left := fun x => Fin.elim0 x.2
    right := fun x => Fin.elim0 x.2
    up := fun x => Fin.elim0 x.2
    origin := fun x => Fin.elim0 x.2 }
  released := ∅
  fits x := Fin.elim0 x.2

theorem both {k : ℕ} (S : GuardScale k) :
    ∃ f : Fold ((plain S.core).addFrames S).host.word,
      f.score = optimum ((plain S.core).addFrames S).host.word ∧
      ∃ P Q : ContactPair f, Disjoint P.circuit.disk Q.circuit.disk := by
  let L := plain S.core
  let f := (S.free (cap S.core)).fold (L.addFrames S).host
  obtain ⟨p,q⟩ := (drawn S.core).extended_full S (cap S.core) rfl rfl
  have small : 44*(ceiling (L.addFrames S).host.word - f.score) < k := by
    rw [show f.score = _ from p,Nat.sub_self,mul_zero]
    exact S.live
  obtain ⟨P,Q,_,_,h,_⟩ := L.disks S (fun a => a.1.elim) small
  exact ⟨f,p.trans q.symm,P,Q,h⟩

end TriAPX.Slots.Two
