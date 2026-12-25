module

public import CubicHP.Placement

/-! Forget the labels of a complete self-avoiding trace and recover
    the unrestricted Fold with exactly the same occupied H sites. -/
@[expose] public section
namespace CubicHP.Build
open Letter

theorem trace_fold {w : Word} {p : Piece} (letters : p.map Prod.fst = w)
    (unique : Single p) (unit : (p.map Prod.snd).IsChain Adj) :
    ∃ f : Fold w, ∀ x, f.Occupied x ↔ (H,x) ∈ p := by
  subst w
  let atSite (i : Idx (p.map Prod.fst)) : Site :=
    p[i.val]'(by simpa only [List.length_map] using i.isLt) |>.2
  have inj : Function.Injective atSite := by
    intro i j eq
    let a : Fin (p.map Prod.snd).length := ⟨i.val,by simpa only [List.length_map] using i.isLt⟩
    let b : Fin (p.map Prod.snd).length := ⟨j.val,by simpa only [List.length_map] using j.isLt⟩
    have hit : (p.map Prod.snd).get a = (p.map Prod.snd).get b := by
      rw [List.get_eq_getElem,List.get_eq_getElem,List.getElem_map,List.getElem_map]
      exact eq
    have same := congrArg Fin.val (List.nodup_iff_injective_get.mp unique hit)
    exact Fin.ext same
  have step (i j : Idx (p.map Prod.fst)) (h : i.val + 1 = j.val) :
      Adj (atSite i) (atSite j) := by
    have lt : i.val+1 < (p.map Prod.snd).length := by
      rw [h]
      simpa only [List.length_map] using j.isLt
    have walk := unit.getElem i.val lt
    simpa only [List.getElem_map,h,atSite] using walk
  refine ⟨⟨atSite,inj,step⟩,?_⟩
  intro x
  constructor
  · rintro ⟨i,hi,e⟩
    rw [mem_hs,List.get_eq_getElem,List.getElem_map] at hi
    exact List.mem_iff_getElem.mpr ⟨i.val,by simpa only [List.length_map] using i.isLt,Prod.ext hi e⟩
  · intro m
    obtain ⟨i,h,e⟩ := List.getElem_of_mem m
    refine ⟨⟨i,by rwa [List.length_map]⟩,?_,congrArg Prod.snd e⟩
    rw [mem_hs,List.get_eq_getElem,List.getElem_map]
    exact congrArg Prod.fst e

end CubicHP.Build
