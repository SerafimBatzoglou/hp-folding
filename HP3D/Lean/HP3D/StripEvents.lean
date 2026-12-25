module

public import HP3D.StripInvoice

/-! Match the eight binary events with the rates of the seven-symbol history graph. The event for a two-gap zero group also eliminates the longer-group variable. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


namespace Detour.Library.Affine
open History

def g5 : Five := fun a _ _ _ _ => a
def r5 : Five := fun a b _ _ _ => !a && b
def t5 : Five := fun a b c _ _ => a && b && c
def w5 : Five := fun a b c d _ => a && (b && c && d)
def z5 : Five := fun a b c d e => a && b && !c && d && e
def k5 : Five := fun a b c d e => a && b && c && d && !e
def y5 : Five := fun a b c _ _ => a && (!b && c)
def u5 : Five := fun a b c d _ => a && !b && (!c && d)

variable (L : Limit)

theorem rate_g : L.rate (atGap g5) = L.stats.G := by
  change L.rate positive = _
  rfl

theorem rate_r : L.rate (atGap r5) = L.stats.R := by
  change _ = L.rate start
  rw [(common L).2.1]
  apply reads L _ _ 5
  intro a i
  simp only [History.begins,positive_at,atGap,r5]
  rfl

theorem rate_t : L.rate (atGap t5) = L.stats.T := by
  simp only [Limit.stats]
  apply reads L _ _ 4
  intro a i
  simp only [History.triple,positive_at,atGap,t5]
  rfl

theorem rate_w : L.rate (atGap w5) = L.stats.W := by
  simp only [Limit.stats]
  apply reads L _ _ 3
  intro a i
  simp only [History.quadruple,History.triple,positive_at,atGap,w5]
  rfl

theorem rate_z : L.rate (atGap z5) = L.stats.Z := by
  simp only [Limit.stats]
  apply reads L _ _ 2
  intro a i
  simp only [History.isolated,positive_at,atGap,z5]
  rfl

theorem rate_k : L.rate (atGap k5) = L.stats.K := by
  simp only [Limit.stats]
  apply reads L _ _ 2
  intro a i
  simp only [History.fourth,positive_at,atGap,k5]
  rfl

theorem rate_y : L.rate (atGap y5) = L.stats.Y := by
  simp only [Limit.stats]
  apply reads L _ _ 4
  intro a i
  simp only [History.singleton,History.begins,positive_at,atGap,y5]
  rfl

theorem rate_u : L.rate (atGap u5) = L.stats.D := by
  rw [L.D_eq]
  apply reads L _ _ 3
  intro a i
  simp only [History.two,History.begins,positive_at,atGap,u5]
  rfl

end Detour.Library.Affine

end HP3D.Profile.Runs.Strip
