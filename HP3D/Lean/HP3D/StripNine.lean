module

public import HP3D.StripEvents

/-! All remaining affine bids on original binary words. The group variables a, b and c are expanded into ordinary pattern coefficients. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


namespace Detour.Library.Affine

def ids : Finset ℕ := {3,5,6,7,19,20,35,36,37}

def invoice : ℕ → Invoice
  | 3 => ⟨200,742,[(-1570,g5),(1340,r5),(1530,t5)]⟩
  | 5 => ⟨200,720,[(-75,g5),(-300,r5),(300,t5),(-300,w5)]⟩
  | 6 => ⟨200,714,[(-72,g5),(-112,r5),(10,t5),(75,z5)]⟩
  | 7 => ⟨200,720,[(-85,g5),(-240,r5),(-45,t5),(85,w5)]⟩
  | 19 => ⟨200,720,[(-45,g5),(-238,r5),(-167,k5)]⟩
  | 20 => ⟨200,720,[(368,g5),(-958,r5),(-387,t5),(-56,w5)]⟩
  | 35 => ⟨60,205,[(9,g5),(-157,r5)]⟩
  | 36 => ⟨15,49,[(6,g5),(-37,r5),(28,y5),(19,u5)]⟩
  | 37 => ⟨96,311,[(41,g5),(-216,r5),(161,y5),(106,u5)]⟩
  | _ => ⟨1,0,[]⟩

theorem represents (L : Limit) {i : ℕ} (h : i ∈ ids) :
    0 < (invoice i).d ∧ (invoice i).price L = L.stats.offer i := by
  simp only [ids,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    refine ⟨by decide,?_⟩
    simp only [Invoice.price,invoice,result,rate_g,rate_r,rate_t,rate_w,rate_z,rate_k,
      rate_y,rate_u,Stats.offer,Stats.a,Stats.b,Stats.c]
    push_cast
    ring

def Paid (i : ℕ) := Train.Pays (invoice i).ask

theorem layouts (h : ∀ i ∈ ids, Paid i) : Compact.Layouts ids := by
  intro L i hi
  obtain ⟨d,r⟩ := represents L hi
  rw [Limit.Achieves,← r]
  exact Invoice.physical d (h i hi) L

end Detour.Library.Affine

end HP3D.Profile.Runs.Strip
