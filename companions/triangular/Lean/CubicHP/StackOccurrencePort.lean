module

public import CubicHP.StackFindPoint

/-! The exact occurrence permutation on original rows using the projected tower and both rank operations. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Positions

open Amplify Clause Normalize
variable {U R : Type} {k : U → R} {x : U → Tape}
    {p : U → Problem} {o : ∀ u, Occ (p u).rows} {j : ∀ u, Fin (p u).vars}
open Expansion

abbrev ports := Mix.degree * Mix.degree
def route := Mix.routing Mix.graphs (by decide +kernel)

def place (a : Problem) (e : Occ a.rows) :=
  (numbering (layout a) ((layout a).var e)).symm
    ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩

theorem place_eq (a : Problem) (e : Occ a.rows) :
    rank (layout a) ((layout a).var e) e = (place a e).val := by
  have t := rank_point (layout a) ((layout a).var e) (place a e)
  simpa only [point,place,Equiv.apply_symm_apply] using t

theorem move (h : Supplies k x p)
    (i : Count k x (Games.atIndex (fun u => slots (p u)) o)) (a : Fin ports) :
    let z := fun u => Normalize.port (layout (p u)) route (o u) a
    Count k x (fun u => (z u).1.1.val) ∧ Selects k x (fun u => ((z u).1.2,(z u).2)) := by
  let v := fun u => (layout (p u)).var (o u)
  let r := fun u => place (p u) (o u)
  let n := fun u => (fiber (layout (p u)) (v u)).card
  let z := fun u => route (n u) (r u,a)
  have var := address (o := o) h i
  have b := total (j := v) h var
  have t : Count k x (fun u => (r u).val) :=
    (rank_fast (o := o) (j := v) h var i).congr fun _ => place_eq _ _
  obtain ⟨dest,port⟩ := Expander.route b (p := r) t a
  have loc := point_fast (j := v) h var (i := fun u => (z u).1) dest
  obtain ⟨row,col⟩ := unpack (p := p)
    (o := fun u => point (layout (p u)) (v u) (z u).1) loc
  exact ⟨row,col.pair port⟩

end CubicHP.Machine.Stack.Positions
