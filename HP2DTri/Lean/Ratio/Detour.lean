module
public import Ratio.Strand

/-! When both P sites are on the same ray, move out to an adjacent
column. The same construction works in all six lattice directions. -/
@[expose] public section
namespace Ratio

def corner (v d : Site) : Site := v + inv (inv d)

theorem corner_spec {d : Site} (hd : d ∈ dirs) (u : Site) :
    let v := u+d
    let c := corner v d
    Adj u c ∧ Across v c d ∧ ¬Ray c d u ∧ ¬Ray v d u := by
  let v := u+d
  let e := inv (inv d)
  let c := v + e
  have tab : ∀ w ∈ dirs, inv (inv w) ∈ dirs ∧ w + inv (inv w) ∈ dirs ∧
      w ≠ inv (inv w) ∧ inv (inv w) + w ≠ 0 ∧ w + inv (inv w) + w ≠ 0 := by
    decide +kernel
  obtain ⟨m,a,b,o,t⟩ := tab _ hd
  have uc : Adj u c := by
    change Adj u (u+d+e)
    rw [add_assoc]
    exact forward a _
  have z : c+d ≠ u := by
    intro eq
    apply t
    apply add_left_cancel (a := u)
    rw [add_zero]
    change u+(d+e+d) = u
    rw [← add_assoc,← add_assoc]
    exact eq
  have vc : Across v c d := by
    refine ⟨forward m v,hd,fun he => b (add_left_cancel he),?_⟩
    intro he
    apply o
    apply add_left_cancel (a := v)
    rw [add_zero,← add_assoc]
    exact he
  have cu : ¬Ray c d u := by
    rintro ⟨n,hn⟩
    cases n with
    | zero => simp at hn; exact uc.ne hn
    | succ k =>
      apply ahead_not_near hd (Or.inr uc.symm) z
      exact ⟨k,by rw [hn,succ_nsmul]; abel⟩
  have vu : ¬Ray v d u := ahead_not_near hd (Or.inl rfl) (forward hd u).ne.symm
  exact ⟨uc,vc,cu,vu⟩

def reserve (a b d x : Site) : Prop :=
  Ray a d x ∨ Ray b d x ∨
    (a+d = b ∧ Ray (corner b d) d x) ∨ (b+d = a ∧ Ray (corner a d) d x)

def route (a b d : Site) : ℕ → List Site
  | 0 => [a,b]
  | n+1 =>
    if a+d = b then a :: zig (corner b d) b d n
    else if b+d = a then zig a (corner a d) d n ++ [b]
    else zig a b d (n+1)

theorem route_spec {a b d : Site} (h : Adj a b) (hd : d ∈ dirs) (n : ℕ) :
    Strand (route a b d n) a b (n+2) ∧ ∀ x ∈ route a b d n, reserve a b d x := by
  cases n with
  | zero =>
    rw [route]
    exact ⟨.pair h,by simp [reserve, Ray.here]⟩
  | succ n =>
    rw [route]
    split
    · rename_i e
      subst b
      obtain ⟨uc,ac,cu,vu⟩ := corner_spec hd a
      obtain ⟨s,r⟩ := zig_spec (show Across (corner (a+d) d) (a+d) d from
        ⟨ac.adj.symm,hd,ac.ba,ac.ab⟩) n
      have free : a ∉ zig (corner (a+d) d) (a+d) d n := fun m => (r _ m).elim cu vu
      refine ⟨s.push uc free,?_⟩
      intro x m
      rcases List.mem_cons.mp m with rfl|mem
      · exact .inl (Ray.here _ _)
      rcases r _ mem with q|q
      · exact .inr (.inr (.inl ⟨rfl,q⟩))
      exact .inr (.inl q)
    split
    · rename_i e
      subst a
      obtain ⟨uc,ac,cu,vu⟩ := corner_spec hd b
      obtain ⟨s,r⟩ := zig_spec ac n
      have free : b ∉ zig (b+d) (corner (b+d) d) d n := fun m => (r _ m).elim vu cu
      refine ⟨s.snoc uc.symm free,?_⟩
      intro x m
      rcases List.mem_append.mp m with mem|mem
      · rcases r _ mem with q|q
        · exact .inl q
        exact .inr (.inr (.inr ⟨rfl,q⟩))
      rw [List.mem_singleton.mp mem]
      exact .inr (.inl (Ray.here _ _))
    · obtain ⟨s,r⟩ := zig_spec (show Across a b d from ⟨h,hd,by assumption,by assumption⟩) (n+1)
      exact ⟨s,fun x m => (r x m).imp_right Or.inl⟩

end Ratio
