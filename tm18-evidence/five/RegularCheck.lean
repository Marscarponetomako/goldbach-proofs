import RegularWord
namespace SmallRun.Regular
open Sesame7Cuts NoRay Sensitive
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 4800000

/-! The verifier is one-sided. The NFA can accept more tapes than the
actual backward reachability set. Every certificate must be closed under
every live transition, including those never seen by a bounded run. -/

variable {G : Graph} {k i j b c a v z r q : ℕ} {U : Table}

def node (k c q : ℕ) := c*k+q

def rowOK (G : Graph) (x w y : ℕ) : Bool :=
  x == 0 || every G.n fun j =>
    !(x.testBit j) || (edge G j w &&& y == edge G j w)

def legal (k : ℕ) (G : Graph) (i v : ℕ) : Bool :=
  if 4*k ≤ v then true else
  if sendR v != G.rev then
    every G.d fun u =>
      (edge G (node k u (i/2)) (i%2)).testBit (node k (left G (v%2) u) (v/4))
  else
    every G.d fun u => every 2 fun b =>
      rowOK G (edge G (node k u (v/4)) b) (v%2)
        (edge G (node k (left G b u) (i/2)) (i%2))

def valid (k : ℕ) (G : Graph) (A : Table) : Bool :=
  decide (0<G.d) && decide (G.d*k ≤ G.n) && (left G 0 0==0) &&
    every G.d (fun u => every 2 (fun b => decide (left G b u<G.d))) &&
    (pre G 0 G.zero==G.zero) && every (2*k) (fun i => legal k G i (A i))

structure Closed (k : ℕ) (G : Graph) (U : Table) : Prop where
  pos : 0<G.d
  count : G.d*k ≤ G.n
  start : left G 0 0=0
  step : ∀ u<G.d, ∀ b<2, left G b u<G.d
  padding : pre G 0 G.zero=G.zero
  moves : ∀ i<2*k, legal k G i (U i)=true

lemma validate {A : Table} (e : ∀ i<2*k, U i=A i) (a : valid k G A=true) :
    Closed k G U := by
  simp only [valid,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at a
  obtain ⟨⟨⟨⟨⟨p,h⟩,s⟩,u⟩,z⟩,j⟩ := a
  refine ⟨p,h,s,?_,z,?_⟩
  · intro i hi b hb
    simpa using each (each u hi) hb
  intro i hi
  rw [e i hi]
  exact each (p:=fun i => legal k G i (A i)) j hi

lemma rowSpec {x w y : ℕ} (h : rowOK G x w y=true) (jb : j<G.n)
    (e : x.testBit j=true) (s : (edge G j w).testBit i=true) : y.testBit i=true := by
  rcases Bool.or_eq_true _ _ |>.mp h with a|a
  · have f : x=0 := by simpa using a
    simp [f] at e
  have l : edge G j w &&& y = edge G j w := by simpa [e] using each a jb
  have m := congrArg (fun z : ℕ => z.testBit i) l
  simpa [s] using m

def cls (G : Graph) := value (left G) 0
def vec (G : Graph) := value (pre G) G.zero

lemma classBound (h : Closed k G U) (l : ℕ) : cls G l<G.d := by
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    by_cases z : l=0
    · simpa [cls,value,z,word] using h.pos
    rw [cls,peel h.start]
    exact h.step _ (ih (l/2) (by omega)) _ (by omega)

lemma newClass (h : Closed k G U) (l : ℕ) (hb : b<2) :
    cls G (2*l+b)=left G b (cls G l) := by
  unfold cls
  rw [peel h.start (2*l+b),show (2*l+b)%2=b by omega,show (2*l+b)/2=l by omega]

lemma newVec (h : Closed k G U) (r : ℕ) :
    (vec G r).testBit i=true ↔ i<G.n ∧
    ∃ j, j<G.n ∧ (edge G i (r%2)).testBit j=true ∧ (vec G (r/2)).testBit j=true := by
  unfold vec
  rw [peel h.padding r,entry]

lemma nodeBound (h : Closed k G U) (ca : c<G.d) (qa : q<k) :
    node k c q < G.n := by
  have m := Nat.mul_le_mul_right k ca
  rw [Nat.succ_mul] at m
  have := h.count
  unfold node;omega

#print axioms validate
#print axioms newVec
end SmallRun.Regular
