module
public import TriAPX.MarkerWalk

/-! Identify the spatial span, arrivals and duration of single
anchors and repeated groups with those used by the word generator. -/
@[expose] public section
namespace TriAPX.Patch.Dimensions
variable (P : Dimensions) (f : Bool) {i : ℕ}

def oneMark (h : i < P.count f) : P.Group := ⟨f,i,1,by decide,h⟩
def repeated : P.Group := ⟨f,P.stem f,P.g,P.counts.1,le_rfl⟩

theorem oneSize (h : i < P.count f) :
    (P.oneMark f h).span = P.stripWidth f i ∧
    (P.oneMark f h).duration = 2*P.stripWidth f i ∧
    (P.oneMark f h).arrival 0 = 0 := by
  have w : P.anchors.width f i = P.stripWidth f i := rfl
  simp only [Group.duration,Group.arrival,Group.span,Group.extra,Group.w,oneMark,
    Nat.sub_self,Nat.add_zero,sub_self,zero_add,P.anchors.increase,w,add_sub_cancel_left]
  exact ⟨trivial,by ring,trivial⟩

theorem repeatedShift (j : ℕ) :
    (P.repeated f).loc j - (P.repeated f).loc 0 = P.turns.shift f (P.stem f+j) := by
  have h (u : ℕ) : P.relative f (P.stem f+u) =
      if f then P.Z+(P.outward (P.q+1)+P.delta u)
      else -(P.outward P.q+P.delta u) := by
    have e := P.lastSockets f (Nat.le_add_right (P.stem f) u)
    rw [socketX,Nat.add_sub_cancel_left] at e
    exact add_left_cancel e
  change orderX f (P.relative f (P.stem f+j))-orderX f (P.relative f (P.stem f+0)) = _
  rw [h,h,Anchors.Turns.shift,Anchors.Turns.first,P.stemIndex,Nat.add_sub_cancel_left]
  have z : P.delta 0 = 0 := by simp [delta]
  change _ = P.delta j
  rw [z]
  unfold orderX
  split_ifs <;> ring

theorem repeatedExtra (j : ℕ) :
    (P.repeated f).extra j = P.turns.extra f (P.stem f+j) := by
  rw [Anchors.Turns.extra,Anchors.Turns.first,P.stemIndex]
  rfl

theorem repeatedArrival (j : ℕ) :
    (P.repeated f).arrival j = P.turns.arrival f (P.stem f+j) := by
  rw [Group.arrival,P.repeatedShift,P.repeatedExtra]
  rfl

theorem repeatedSize :
    (P.repeated f).span = P.turns.span f ∧ (P.repeated f).duration = P.turns.duration f := by
  have e : P.stem f+(P.g-1) = P.anchors.n f-1 := by
    change P.stem f+(P.g-1) = P.stem f+P.g-1
    have := P.counts
    omega
  have s : (P.repeated f).span = P.turns.span f := by
    rw [Group.span,P.repeatedShift,Anchors.Turns.span,←e]
    rfl
  exact ⟨s,by rw [Group.duration,s,P.repeatedExtra]; rfl⟩

end TriAPX.Patch.Dimensions
