module

public import SquareFold.LaneRecover

/-! A checked batch test. The width tests constrain even malicious input
integers. A set result bit implies a geometric certificate for that field. -/
@[expose] public section
namespace SquareFold.Lane
open Circle Circle.Partial

def fits (n k x : ℕ) := (x &&& broadcast n (2^k-1)) == x

variable {n k x m d c s l w u v anchor i t : ℕ}

theorem fit_fields (b : k ≤ 128) (h : fits n k x = true) :
    View n x (read x) ∧ ∀ i, i < n → read x i < 2^k := by
  have sm : 2^k-1 < B := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) b
    unfold B; omega
  have e := beq_iff_eq.mp h
  have g (i : ℕ) := congrArg (fun y => read y i) e
  constructor
  · intro i
    split
    · rfl
    rename_i a
    have z := g i
    simp only [read_and,broadcast_view n sm i,ite_eq_right a,Nat.and_zero] at z
    exact z.symm
  intro i a
  have z := g i
  simp only [read_and,broadcast_view n sm i,ite_eq_left a] at z
  exact (show read x i ≤ 2^k-1 from z ▸ Nat.and_le_right).trans_lt
    (Nat.sub_lt (Nat.two_pow_pos _) (by decide))

theorem fit_narrow (h : fits n 116 x = true) : Narrow n x (read x) :=
  let q := fit_fields (by decide) h
  ⟨q.1,q.2⟩

def results (n d t c s l w u v anchor : ℕ) :=
  if fits n 128 c && fits n 128 s && fits n 128 l && fits n 128 w &&
      fits n 116 u && fits n 116 v && fits n 116 anchor
  then success n t (score n d c s l w u v anchor)
  else 0

theorem read_result (hd : d ≤ 128) (t1 : t ≤ T) (hi : i < n)
    (ok : read (results n d t c s l w u v anchor) i = 1) :
    read u i < T ∧ read v i < T ∧
    Single.success t (Single.score d (read c i) (read s i) (read l i) (read w i)
      (read u i) (read v i) (read anchor i)) = true := by
  unfold results at ok
  split at ok
  · rename_i yes
    simp only [Bool.and_eq_true] at yes
    obtain ⟨⟨⟨⟨⟨⟨ec,es⟩,el⟩,ew⟩,eu⟩,ev⟩,ea⟩ := yes
    have hu := fit_narrow eu
    have hv := fit_narrow ev
    have q := success_ok hd t1 (fit_fields le_rfl ec).1 (fit_fields le_rfl es).1
      (fit_fields le_rfl el).1 (fit_fields le_rfl ew).1 hu hv (fit_narrow ea)
    refine ⟨hu.bound i hi,hv.bound i hi,?_⟩
    rw [q.view.get hi] at ok
    exact Bool.toNat_eq_one.mp ok
  simp at ok

theorem path_of_result {col : Fin m → Bool} {p : Info m}
    (hd : d ≤ 128) (t0 : 2 ≤ t) (t1 : t ≤ T) (hi : i < n)
    (masks : Single.Masks col p (read c i) (read s i) (read l i))
    (root : first (read u i) < 2^m) (endpt : read anchor i = first (read u i)*2^m)
    (ok : read (results n d t c s l w u v anchor) i = 1) :
    ∃ q : Path m, q.test p col = true ∧ t ≤ q.value p := by
  obtain ⟨left,right,hit⟩ := read_result hd t1 hi ok
  exact Single.certified masks left right root endpt t0 hit

theorem hit_of_result {col : Fin m → Bool} {p : Info m} {g : Fin m → ℕ} {r j : ℕ}
    (validG : valid r j col g) (fit : p.fits g)
    (hd : d ≤ 128) (t0 : 2 ≤ t) (t1 : t ≤ T) (hi : i < n)
    (masks : Single.Masks col p (read c i) (read s i) (read l i))
    (root : first (read u i) < 2^m) (endpt : read anchor i = first (read u i)*2^m)
    (ok : read (results n d t c s l w u v anchor) i = 1) : Orbit.HitTarget t g := by
  obtain ⟨q,e,b⟩ := path_of_result hd t0 t1 hi masks root endpt ok
  obtain ⟨accepted,le⟩ := Path.validated validG fit e
  exact ⟨q.plan,accepted,b.trans le⟩

end SquareFold.Lane
