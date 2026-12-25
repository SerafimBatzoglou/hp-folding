module

public import CubicHP.TrackTileShape

/-! Build one machine from finitely many recipe evaluators. A rule
may be proved alone or as a member of a whole family. -/
@[expose] public section
namespace CubicHP.Ratio
open Slide Cost CubicHP.Machine.Stack
noncomputable section

namespace Frontier.Interval.Edit

def TileRoute (k : ℕ) := CoreRoutes fun d => d.Tile ∧ d.op.code = k
def TileRoutes (ks : List ℕ) := ∀ k ∈ ks, TileRoute k

theorem TileRoutes.append {ks js : List ℕ} (a : TileRoutes ks) (b : TileRoutes js) :
    TileRoutes (ks ++ js) := by
  intro k e
  rcases List.mem_append.mp e with m|m
  · exact a k m
  exact b k m

theorem TileRoutes.of_family {ks : List ℕ}
    (v : CoreRoutes fun d => d.Tile ∧ d.op.code ∈ ks) : TileRoutes ks := by
  intro k e t u
  obtain ⟨f,p,c⟩ := v t u
  refine ⟨f,p,?_⟩
  intro w o b a z d h y
  exact c w o b a z h ⟨y.1,y.2.symm ▸ e⟩

theorem TileRoutes.dispatch {ks : List ℕ} (v : TileRoutes ks) :
    CoreRoutes fun d => d.Tile ∧ d.op.code ∈ ks := by
  induction ks with
  | nil =>
    intro t u
    refine ⟨fun _ _ _ _ _ _ => (0,0,0),?_,?_⟩
    · intro U x w i o b a z j m n p
      exact .const _ (0,0,0)
    intro w o b a z d h g
    exact False.elim (List.not_mem_nil g.2)
  | cons k ks ih =>
    intro t u
    obtain ⟨f,p,c⟩ := v k List.mem_cons_self t u
    obtain ⟨g,r,l⟩ := ih (fun j e => v j (List.mem_cons_of_mem _ e)) t u
    refine ⟨fun w o b a z => if (Job.mk w t u o b a z).op.code = k
      then f w o b a z else g w o b a z,?_,?_⟩
    · intro U x w i o b a z j m n q
      simp only [ite_apply]
      exact (test_code k i t u o b m n).loc (p i o b m n q) (r i o b m n q)
    intro w o b a z d h y
    change d.localBoard.Draw d.free (if d.op.code = k then _ else _)
    split <;> rename_i e
    · exact c w o b a z h ⟨y.1,e⟩
    exact l w o b a z h ⟨y.1,(List.mem_cons.mp y.2).resolve_left e⟩

theorem TileRoutes.all (v : TileRoutes fixedCodes) : AfterPads := by
  intro t u
  obtain ⟨f,p,c⟩ := v.dispatch t u
  refine ⟨f,p,?_⟩
  intro w o b a z d h y
  have e := h.tile y.1.1 y.1.2 y.2
  exact c w o b a z h ⟨e,e.codes⟩

end Frontier.Interval.Edit

open Frontier.Interval.Edit in
theorem tile_cases_suffice (p : TileRoutes pairs) (q : TileRoutes triples)
    (r : TileRoutes flexible) : Target :=
  fixed_tiles_suffice ((p.append q).append r).all

end
end CubicHP.Ratio
