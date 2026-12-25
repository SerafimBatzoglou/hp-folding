module

public import CubicHP.FrontierProgram

/-! A checked successor for each of the 36 run pairs. State numbers,
prices, partial matches and bit fields are all untrusted data. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Packed

structure Card where
  flag : ℕ
  debt : ℕ
  held : Quad Bag

def Card.valid (s : Card) :=
  ready s.held.a && ready s.held.b && ready s.held.c && ready s.held.d

def Card.node (s : Card) (g : Program) : Node :=
  ⟨s.flag,s.debt,⟨unpack g.tape.a.key s.held.a,unpack g.tape.b.key s.held.b,
    unpack g.tape.c.key s.held.c,unpack g.tape.d.key s.held.d⟩⟩

def Card.start (s : Card) (f : ℕ) :=
  s.flag == f && s.held.a.isEmpty && s.held.b.isEmpty && s.held.c.isEmpty && s.held.d.isEmpty

def tests (g : Program) (p q : Quad Bag) (w : Quad Stream) (a : Quad ℕ) :=
  g.tape.a.run p.a q.a w.a a.a && g.tape.b.run p.b q.b w.b a.b &&
  g.tape.c.run p.c q.c w.c a.c && g.tape.d.run p.d q.d w.d a.d

def total (g : Program) (f : ℕ → ℕ) (a : Quad ℕ) :=
  g.left*(f a.a + f a.b) + g.right*(f a.c + f a.d)

def diff (a : Quad ℕ) : Quad ℤ := ⟨net a.a,net a.b,net a.c,net a.d⟩

def step (g : Program) (s t : Card) (z : Pair) (a : Quad ℕ) :=
  t.flag%2 == next z%2 && (next z < 2 || 2 ≤ t.flag) &&
  s.debt + g.factor*cost s.flag z + total g minus a ≤ t.debt + total g plus a &&
  tests g s.held t.held (chunk s.flag z) a

def target (y : ℕ) := y &&& 1023
def pay (y : ℕ) : Quad ℕ := ⟨y >>> 10,y >>> 31,y >>> 52,y >>> 73⟩
def read (trace : ℕ) (z : Pair) := trace >>> (94 * (6*z.1.val+z.2.val))

def check (g : Program) (deck : ℕ → Card) (n i trace : ℕ) :=
  let s := deck i
  s.valid && s.debt ≤ 12*g.factor &&
    pairs.all fun z =>
      let y := read trace z
      target y < n && step g s (deck (target y)) z (pay y)

variable {g : Program} {s t : Card} {a : Quad ℕ} {z : Pair} {f n i : ℕ}
    {deck : ℕ → Card}

theorem Card.blank_of_start (h : s.start f) : s.flag = f ∧ (s.node g).waiting = blank := by
  simp [start] at h
  obtain ⟨⟨⟨⟨e,p⟩,q⟩,r⟩,v⟩ := h
  exact ⟨e,by simp [node,p,q,r,v,unpack,blank]⟩

theorem value_diff (g : Program) (a : Quad ℕ) :
    g.config.value (diff a) = (total g plus a:ℤ) - (total g minus a:ℤ) := by
  simp only [Config.value,diff,net,total,Program.config,Nat.cast_add,Nat.cast_mul]
  ring

theorem step_sound (ok : g.compile) (p : s.valid) (q : t.valid) (h : step g s t z a) :
    g.config.Edge (s.node g) z (t.node g) := by
  simp only [step,tests,Card.valid,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    beq_iff_eq] at p q h
  obtain ⟨⟨⟨flag,ge⟩,l⟩,⟨⟨m,j⟩,k⟩,r⟩ := h
  obtain ⟨a₁,a₂,a₃,a₄⟩ := Program.prepared ok s.flag z
  refine ⟨⟨flag,fun _ => by change 2 ≤ t.flag; omega⟩,diff a,?_,?_⟩
  · exact ⟨Tape.correct a₁ p.1.1.1 q.1.1.1 m,Tape.correct a₂ p.1.1.2 q.1.1.2 j,
      Tape.correct a₃ p.1.2 q.1.2 k,Tape.correct a₄ p.2 q.2 r⟩
  rw [value_diff]
  change (s.debt:ℤ) + (g.factor:ℤ)*cost s.flag z ≤ t.debt + _
  rw [← Nat.cast_mul]
  omega

def Certified (g : Program) (deck : ℕ → Card) (n i : ℕ) := ∃ tr, check g deck n i tr

theorem bounded (h : Certified g deck n i) :
    (deck i).valid ∧ (deck i).debt ≤ 12*g.factor := by
  obtain ⟨y,p⟩ := h
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at p
  exact p.1

theorem closed (ok : g.compile) (l : 2 ≤ n) (a : (deck 0).start 2) (b : (deck 1).start 3)
    (h : ∀ i < n, Certified g deck n i) :
    Closed g.config (fun s => ∃ i < n, s = (deck i).node g) := by
  constructor
  · intro d
    by_cases e : d%2 = 0
    · obtain ⟨m,t⟩ := Card.blank_of_start (g := g) a
      exact ⟨_,⟨0,by omega,rfl⟩,by simp [Covers,Card.node,m,e],t⟩
    obtain ⟨m,t⟩ := Card.blank_of_start (g := g) b
    exact ⟨_,⟨1,by omega,rfl⟩,by simp [Covers,Card.node,m]; omega,t⟩
  · rintro _ ⟨i,r,rfl⟩
    exact (bounded (h i r)).2
  rintro _ ⟨i,r,rfl⟩ z
  obtain ⟨u,v⟩ := h i r
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at v
  have p := List.all_eq_true.mp v.2 z (pair_mem z)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at p
  exact ⟨_,⟨_,p.1,rfl⟩,step_sound ok v.1.1 (bounded (h _ p.1)).1 p.2⟩

theorem certify (g : Program) (deck : ℕ → Card) (n i trace : ℕ) (h : check g deck n i trace) :
    Certified g deck n i := ⟨trace,h⟩

end CubicHP.Ratio.Frontier.Packed
