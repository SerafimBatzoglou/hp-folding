module

public import SquareFold.LaneMove

/-! The integer checker reconstructs a path in the existing certificate
language. Its final price is a lower bound even with partial gap data. -/
@[expose] public section
namespace SquareFold.Lane.Single
open Circle Circle.Partial

variable {n c s l x y w anchor t d u v : ℕ} {a i j : Fin n} {col : Fin n → Bool} {p : Info n}

def Powers (ys : List ℕ) := ∀ y ∈ ys, y = 0 ∨ One y

theorem cut_powers {ys : List ℕ} (h : Powers ys) (t : v < T) (d : ℕ) :
    Powers (cut d v ys) := by
  induction d generalizing v ys with
  | zero => exact h
  | succ d ih =>
    rw [cut]
    apply ih _ ((tail_le _).trans_lt t)
    intro y e
    rcases List.mem_cons.mp e with rfl|e
    · by_cases z : v = 0
      · subst v; left; rfl
      obtain ⟨r,_,g⟩ := first_pow z t
      exact .inr ⟨r,g⟩
    exact h _ e

theorem active_step {i j : ℕ} {clear use : Bool}
    (ok : (step c s l i j x y clear use).ok = true) (active : x ≠ 0) :
    i < x ∧ x < y ∧ y < j := by
  simp only [step,active,ne_eq,not_false_eq_true,decide_true,Bool.not_true,Bool.false_or,
    Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨ok.1.1.1.1,ok.1.1.1.2,ok.1.1.2⟩

theorem recover (m : Masks col p c s l) (k : ℕ) (f : Bool) (old : col i ≠ col j)
    (left : u < T) {ys : List ℕ} (right : Powers ys)
    (ok : (walk c s l w k (code a i) (code a j) f u ys).ok = true) :
    ∃ ws, pathOK p col a i j f ws = true ∧
      (walk c s l w k (code a i) (code a j) f u ys).gain ≤ pay p i j ws := by
  induction ys generalizing k i j f u with
  | nil => exact ⟨[],rfl,le_rfl⟩
  | cons r ys ih =>
    by_cases z : u = 0
    · subst u
      exact ⟨[],rfl,(walk_zero _ _ _ _ _ _ _ _ _).le⟩
    have hx := first_ne z left
    simp only [walk,Bool.and_eq_true] at ok
    obtain ⟨o,inner,e⟩ := active_step ok.1 hx
    obtain ⟨rank,_,eq⟩ := first_pow z left
    have start : code a a ≤ code a i := by
      rw [← not_lt,ordered]
      simp [turn]
    obtain ⟨x,ex⟩ := of_code ⟨rank,eq⟩ (start.trans o.le) (inner.trans (e.trans (before a j)))
    have one : One r := (right r List.mem_cons_self).resolve_left (by omega)
    obtain ⟨y,ey⟩ := of_code one (start.trans (o.trans inner).le) (e.trans (before a j))
    subst r
    rw [ex] at o inner ok
    obtain ⟨new,mode,permit,face,gain⟩ :=
      step_of_masks m _ _ old (ordered.mp o) (ordered.mp inner) (ordered.mp e) ok.1
    obtain ⟨ws,hws,credit⟩ := ih _ _ new ((tail_le _).trans_lt left)
      (fun _ h => right _ (List.mem_cons_of_mem _ h)) ok.2
    refine ⟨⟨mode,x,y⟩::ws,?_,?_⟩
    · rw [pathOK,permit,face,Bool.true_and]
      exact hws
    rw [walk,pay]
    simp only [ex]
    exact Nat.add_le_add gain credit

theorem certified (m : Masks col p c s l) (left : u < T) (right : v < T)
    (root : first u < 2^n) (endpt : anchor = first u * 2^n)
    (target : 2 ≤ t) (h : success t (score d c s l w u v anchor)) :
    ∃ q : Path n, q.test p col = true ∧ t ≤ q.value p := by
  have y := cut_powers (ys := []) (fun _ e => by cases e) right (d+1)
  rw [success,score] at h
  cases cutEq : cut (d+1) v [] with
  | nil => simp [cutEq,opening] at h
  | cons b ys =>
    rw [cutEq] at h y
    simp only [opening,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨ne,le⟩,hi⟩,opp⟩,ok⟩,paying⟩ := h
    have nu : u ≠ 0 := fun e => ne (by rw [e]; rfl)
    obtain ⟨r,_,er⟩ := first_pow nu left
    rw [er,Nat.pow_lt_pow_iff_right (by decide : 1 < 2)] at root
    let a : Fin n := ⟨r,root⟩
    have ea : first u = code a a := er.trans (begin_code a).symm
    have ep : anchor = cap a := by rw [endpt,er,← pow_add]; rfl
    rw [ep] at hi
    rw [ea] at le
    have one := (y b List.mem_cons_self).resolve_left (by omega)
    obtain ⟨j,ej⟩ := of_code one le.le hi
    subst b
    rw [ea,m.label,m.label] at opp
    rw [ea] at ok
    have good := of_decide_eq_true paying
    rw [ea,ep,m.outside le] at good
    obtain ⟨ws,hws,wins⟩ := recover m 0 true (xor_ne opp) ((tail_le _).trans_lt left)
      (fun _ e => y _ (List.mem_cons_of_mem _ e)) ok
    have cp : p.credit j a = (p.far j a).toNat := by
      unfold Info.credit; cases p.far j a <;> rfl
    have bound := good.trans (Nat.add_le_add wins cp.ge)
    cases ws with
    | nil =>
      rw [pay,cp] at bound
      have := bit_cost (p.far j a)
      omega
    | cons z zs => exact ⟨⟨a,j,z,zs⟩,hws,bound⟩

end SquareFold.Lane.Single
