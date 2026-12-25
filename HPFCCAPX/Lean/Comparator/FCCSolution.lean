import FCCBridge

/-! Exact binary witness equivalence and the independent APX reduction. -/
namespace FCCSpec
open FccHP NPComplete.CookLevin
variable {w a : Bits} {k : ℕ}

open StepCode in
theorem accepted (h : Format.check w a = some k) :
    ∃ p, Legal w p ∧ Represents w a p ∧ contacts w p = k := by
  have len := Format.check_size _ _ _ h
  obtain ⟨b,rfl,v⟩ := (Format.check_iff _ _ _).mp h
  unfold verify at v
  split at v
  · rename_i h
    let f := walk (parse _ b) h
    refine ⟨coords f, legal f, ⟨len,?_⟩, (count_eq f).trans (Option.some.inj v)⟩
    intro i j e
    have m : i.val < (Format.word w).length-1 := by simp [Format.word]; omega
    rw [block_eq, Scan.read_index b ⟨i.val,m⟩, moves]
    change trace (parse _ b) j.val - trace (parse _ b) i.val = _
    rw [← e, trace, dite_eq_left m, add_sub_cancel_left]
  contradiction

def code (f : Fold (Format.word w)) := List.ofFn (StepCode.emit _ (StepCode.record f))

open StepCode in
theorem coding (f : Fold (Format.word w)) : Represents w (code f) (coords f) := by
  refine ⟨by rw [code,List.length_ofFn]; simp [size,Format.word],?_⟩
  intro i j e
  have m : i.val < (Format.word w).length-1 := by simp [Format.word]; omega
  rw [code, block_eq, Scan.read_index _ ⟨i.val,m⟩, moves, read_emit]
  have eq : indices w j = ⟨i.val+1,by omega⟩ := Fin.ext e.symm
  unfold coords
  rw [eq]
  exact (code_ok _ (f.step _ _ rfl)).symm

open StepCode in
theorem uniqueCode (f : Fold (Format.word w)) (h : Represents w a (coords f)) : a = code f := by
  have L : a.length = size (Format.word w) := by rw [h.1]; simp [size,Format.word]
  let b : Protect.Bits (size (Format.word w)) := fun i => a.get (i.cast L.symm)
  have ha : a = List.ofFn b := (Format.get_iff a b).mp (by rw [Format.get,dite_eq_left L])
  have z : parse (Format.word w) b = record f := by
    funext i
    have d : i.val < w.length-1 := by simpa [Format.word] using i.isLt
    let j : Fin w.length := ⟨i.val,by omega⟩
    let k : Fin w.length := ⟨i.val+1,by omega⟩
    have e := (h.2 j k rfl).symm.trans ((coding f).2 j k rfl)
    rw [ha, code, block_eq, block_eq, Scan.read_index b i, Scan.read_index _ i,
      moves, moves, read_emit] at e
    exact (show ∀ x y : Fin 16, y.val < 12 → step x = step y → x = y by decide)
      _ _ (allowed _ (valid f) i) e
  rw [code, ← z, ha]
  apply congrArg List.ofFn
  funext i
  obtain ⟨⟨j,k⟩,rfl⟩ := (finProdFinEquiv (m := (Format.word w).length-1) (n := 4)).surjective i
  simp [emit,parse]

theorem exact_check : Format.check w a = some k ↔
    ∃ p, Legal w p ∧ Represents w a p ∧ contacts w p = k := by
  refine ⟨accepted,?_⟩
  rintro ⟨p,h,rep,rfl⟩
  let f := liftWalk p h
  have e : coords f = p := coords_lift p h
  rw [uniqueCode f (e.symm ▸ rep : Represents w a (coords f)), ← e, count_eq]
  exact (Format.check_iff _ _ _).mpr ⟨_,rfl,StepCode.every f⟩

theorem target : Target := by
  obtain ⟨t,dec,bounds,_⟩ := FccHP.fcc_certified.1
  refine ⟨fun w => ⟨_,legal (line (Format.word w))⟩,?_,
    (fun x => Format.check x.1 x.2),t,dec,fun _ _ _ => exact_check,bounds⟩
  intro w p h
  exact ⟨_,by simpa only [coords_lift] using coding (liftWalk p h)⟩

def source (D : Bits → Prop) (mx : Bool) (v : Objective) : Source.Problem :=
  ⟨D, if mx then .maximize else .minimize, v⟩

theorem good_iff {D : Bits → Prop} {mx : Bool} {v : Objective} {x y : Bits} {r : ℚ} :
    Good mx v x y r ↔ (source D mx v).good x y r := by
  cases mx <;> rfl

theorem factors {h g : ℚ → ℚ} (a : RatioPair h g) : Factors h g := by
  obtain ⟨⟨u,v,bu,bv,c⟩,d⟩ := a
  exact ⟨⟨u,v,bu,bv,fun x r z => ⟨(c x r z).1,(c x r z).2.1⟩⟩,d⟩

theorem hard : Hardness := by
  rintro D mx v domain m bound ⟨e⟩ baseline ⟨time⟩ b lo base
  have a : APX (source D mx v) :=
    ⟨⟨domain,m,bound,e,baseline,time,b,lo,fun x h => good_iff.mp (base x h)⟩⟩
  obtain ⟨h,g,fg,d⟩ := FccHP.fcc_certified.2 _ a
  refine ⟨h,g,factors fg,?_⟩
  intro r hr
  obtain ⟨word,recov,m₁,m₂,t₁,t₂,ok⟩ := d r hr
  refine ⟨word,recov,m₁,m₂,t₁,t₂,?_⟩
  intro x hx
  obtain ⟨size,cap,feasible,transfer,_⟩ := ok x hx
  refine ⟨size,fun y => ⟨cap y,feasible y⟩,?_⟩
  intro p legalP a rep better
  apply (good_iff (D := D)).mpr
  apply transfer
  refine ⟨contacts _ p,exact_check.mpr ⟨p,legalP,rep,rfl⟩,?_⟩
  intro y k e
  obtain ⟨q,l,_,rfl⟩ := accepted e
  exact better q l

theorem certified : Claim := ⟨target,hard⟩

#print axioms certified
end FCCSpec
