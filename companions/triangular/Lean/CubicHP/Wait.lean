module

public import CubicHP.Incidence

/-! A common bound for the forward search on both data and supply.
    After a bounded plain stretch we find a one, a four, or the end. -/
@[expose] public section
namespace CubicHP

def waitLength : List ℕ → ℕ
  | [] => 0
  | q::qs => if q = 0 ∨ q = 2 then 1+waitLength qs else 0

def Frequent (B : ℕ) (ds : List ℕ) :=
  ∀ l r, ds = l++r → waitLength r ≤ B

variable {l r ds : List ℕ} {B M w g : ℕ}

theorem wait_append (l r : List ℕ) : waitLength (l++r) ≤ l.length + waitLength r := by
  induction l with
  | nil => simp
  | cons q l ih =>
    rw [List.cons_append,waitLength,List.length_cons]
    split <;> omega

theorem wait_break (l r : List ℕ) (h : ¬ Plain l) : waitLength (l++r) ≤ l.length := by
  induction l with
  | nil => exact (h (by simp [Plain])).elim
  | cons q l ih =>
    rw [List.cons_append,waitLength,List.length_cons]
    split
    next a =>
      have p : ¬ Plain l := fun u => h (by simpa [Plain] using And.intro a u)
      have := ih p
      omega
    next => omega

theorem Frequent.prepend (h : Frequent B r) (a : l.length + waitLength r ≤ B) :
    Frequent B (l++r) := by
  intro u v eq
  rcases List.append_eq_append_iff.mp eq with ⟨z,_,e⟩|⟨z,p,e⟩
  · exact h _ _ e
  · rw [e]
    have w := wait_append z r
    rw [p,List.length_append] at a
    omega

theorem frequent_nil (B : ℕ) : Frequent B [] := by
  intro l r eq
  simp at eq
  simp [eq.2,waitLength]

theorem Frequent.turn (h : Frequent B r) : Frequent B (1::r) := by
  intro u v e
  cases u with
  | nil =>
    rw [List.nil_append] at e
    rw [← e]
    simp [waitLength]
  | cons x u => exact h _ _ (List.cons.inj e).2

theorem Intervals.frequent (p : Intervals B ds) :
    Frequent (2*B) ds ∧ waitLength ds < B := by
  have step (a b : List ℕ) (len : a.length < B) (h : Frequent (2*B) (a++b)) :
      Frequent (2*B) (passes a ++ b) ∧ waitLength (passes a ++ b) < B := by
    have e : passes a ++ b = a ++ 1::(a.reverse ++ 1::(a++b)) := by simp [passes]
    rw [e]
    constructor
    · apply Frequent.prepend
      · apply Frequent.turn
        exact h.turn.prepend (by simp [waitLength]; omega)
      · simp [waitLength]; omega
    · have w := wait_append a (1::(a.reverse ++ 1::(a++b)))
      simp [waitLength] at w
      omega
  induction p with
  | @last a _ len =>
    have t := step a [] len ((frequent_nil _).prepend (by simp [waitLength]; omega))
    simpa using t
  | @more a b _ len _ ih =>
    apply step a (2::b) len
    have head : Frequent (2*B) (2::b) := by
      have u := ih.2
      exact Frequent.prepend (l := [2]) ih.1 (by simp; omega)
    have u := ih.2
    exact head.prepend (by rw [waitLength]; split <;> omega)

theorem data_frequent (s : Side) (x y : Name M w) (pos : 0 < w) :
    Frequent (4*K w) (data s x y).gates := by
  let hit := fun i j k => dataHit ⟨s,x i j,y i j⟩ k
  let put := fun g : Gate => if g.hit then 4 else g.width
  have bound (is : List (Fin M)) :
      let ds := (is.flatMap fun i => packet (hit i)).map put
      Frequent (4*K w) ds ∧ waitLength ds ≤ K w := by
    induction is with
    | nil => exact ⟨frequent_nil _,Nat.zero_le _⟩
    | cons i is ih =>
      dsimp only at ih ⊢
      rw [List.flatMap_cons,List.map_append]
      have len : ((packet (hit i)).map put).length = K w := by rw [List.length_map,packet_length]
      have bad : ¬ Plain ((packet (hit i)).map put) := by
        intro good
        obtain ⟨a,ha,u⟩ := data_fires s x y pos i
        have : 4 ∈ (packet (hit i)).map put := List.mem_map.mpr ⟨a,ha,by simp [put,u]⟩
        have := good _ this
        omega
      exact ⟨ih.1.prepend (by have := ih.2; omega),(wait_break _ _ bad).trans len.le⟩
  exact (bound (List.finRange M)).1

theorem Graph.frequent (G : Graph g) (name : Vertex → Name M w) (pos : 0 < w)
    {s : Strand} (mem : s ∈ G.strands name) (col : s.white = false) :
    Frequent (4*K w) s.gates := by
  simp only [strands,List.mem_append,List.mem_ofFn,List.mem_replicate] at mem
  rcases mem with ((⟨_,rfl⟩|⟨_,rfl⟩)|⟨_,rfl⟩)|⟨_,rfl⟩
  · exact data_frequent _ _ _ pos
  · exact data_frequent _ _ _ pos
  · rw [show 4*K w = 2*(2*K w) by omega]
    exact (supply_intervals _ _ pos).frequent.1
  · contradiction

theorem wait_split (ds : List ℕ) :
    ∃ a b, ds = a++b ∧ Plain a ∧ a.length = waitLength ds ∧
      (b = [] ∨ ∃ q r, b = q::r ∧ q ≠ 0 ∧ q ≠ 2) := by
  induction ds with
  | nil => exact ⟨[],[],rfl,by simp [Plain],rfl,.inl rfl⟩
  | cons q ds ih =>
    by_cases u : q = 0 ∨ q = 2
    · obtain ⟨a,b,rfl,h,e,t⟩ := ih
      exact ⟨q::a,b,rfl,by simpa [Plain] using And.intro u h,
        by rw [waitLength,ite_eq_left u,List.length_cons,e,Nat.add_comm],t⟩
    · exact ⟨[],q::ds,rfl,by simp [Plain],by simp [waitLength,u],.inr ⟨q,ds,rfl,by tauto,by tauto⟩⟩

end CubicHP
