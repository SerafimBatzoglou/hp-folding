module

public import CubicHP.TrackLetters

/-! Extract a legal non-idle catalogue instance, together with all
data used for drawing and charging its selected interval. -/
@[expose] public section
namespace CubicHP.Ratio
open Slide
noncomputable section
namespace Frontier.Interval.Edit
open Opt

namespace Job

def atoms (d : Job) := (d.stock.drop d.base).take d.op.width

variable {d : Job}

theorem Live.pattern (h : d.Live) :
    ∃ p ∈ catalogue d.table.1 d.table.2.1, valid p d.atoms ∧ d.op.code = p.tag := by
  rcases h.batch_ok.legal with e|⟨p,m,v,x⟩
  · have eq : d.op.rule = recipe 0 := by
      change recipe (record d.moves d.owner).pick.tag = recipe 0
      rw [e]
    obtain ⟨i,_,_,_,u,v,b⟩ := anchor h.block h.active
    have m : d.mark i ∈ d.items := h.use.in_row d.o d.b (by omega)
    rw [items_eq] at m
    have f : d.mark i ∈ d.group := by
      rw [group_eq]
      exact owned_mem h.before_end m (by rw [Nat.zero_add]; exact v)
    change 0 < (d.mark i).bonus at b
    change d.mark i ∈ d.op.slots d.base d.owner at f
    unfold Action.slots at f
    rw [eq] at f
    rcases List.mem_append.mp f with g|g
    · obtain ⟨j,_,y⟩ := List.mem_map.mp g
      rw [← y] at b
      change 0 < d.op.credit j at b
      unfold Action.credit at b
      rw [eq] at b
      simp [recipe] at b
    simp [recipe] at g
  exact ⟨p,m,v,congrArg Pick.tag x⟩

structure Known (d : Job) (r : ℕ) : Prop where
  live : d.Live
  fragment : d.Fragment r
  batch : Batch d.table.1 d.table.2.1 d.stock d.moves 0 0 d.owner
  pattern : ∃ p ∈ catalogue d.table.1 d.table.2.1, valid p d.atoms ∧ d.op.code = p.tag
  time : ∀ i ≤ d.width, d.localBoard.time i = d.tickAt (d.a+i) - d.tickAt d.a
  hydro : ∀ j ≤ d.localBoard.duration,
    d.localBoard.H j ↔ d.w[orient d.w d.rev (d.tickAt d.a+j)]? = some Letter.H
  charge : d.localBoard.charge = ∑ i ∈ Finset.range d.width, d.billAt i

theorem Live.known (h : d.Live) : ∃ r, d.Known r := by
  obtain ⟨r,f⟩ := h.fragment
  exact ⟨r,h,f,h.batch_ok,h.pattern,fun _ => h.time,fun _ => h.hydro,h.charge⟩

end Job

def FragmentRoutes :=
  ∀ t v, ∃ F : Routes, RouteTime F ∧ ∀ w o b a z r,
    let d := Job.mk w t v o b a z
    d.Known r → d.localBoard.Draw d.free (F w o b a z)

theorem FragmentRoutes.localRoutes (p : FragmentRoutes) : LocalRoutes := by
  intro t v
  obtain ⟨F,u,e⟩ := p t v
  refine ⟨F,u,?_⟩
  intro w h o b a z l c
  have j : (Job.mk w t v o b a z).Live := ⟨h,l,c⟩
  obtain ⟨r,g⟩ := j.known
  exact e w o b a z r g

end Frontier.Interval.Edit

open Frontier.Interval.Edit in
theorem fragments_suffice (p : FragmentRoutes) : Target :=
  local_routes_suffice p.localRoutes

end
end CubicHP.Ratio
