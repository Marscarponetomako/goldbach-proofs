import Bounds
namespace SmallRun.Regular
open Sesame7Cuts NoRay Sensitive
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 4800000

/-! A right language is read with arbitrary zero padding. At the far end the
chosen set of final nodes must be a fixed point of the zero predecessor.
The same fold computes the left DFA, reading from the far end inward. -/

structure Graph where
  rev : Bool
  d : ℕ
  n : ℕ
  delta : ℕ
  rows : ℕ
  zero : ℕ

variable {f : ℕ → ℕ → ℕ} {z n t i b v : ℕ} {G : Graph}

def word (f : ℕ → ℕ → ℕ) (z : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => z
  | t+1,v => if v==0 then z else f (v%2) (word f z t (v/2))

theorem coherent (f : ℕ → ℕ → ℕ) (z : ℕ) (r : v<2^t) :
    word f z t v = word f z (t+n) v := by
  induction t generalizing v with
  | zero =>
    have h : v=0 := by simp only [Nat.pow_zero] at r;omega
    subst v
    cases n <;> simp [word]
  | succ t ih =>
    rw [Nat.succ_add,word,word]
    rw [ih (v:=v/2) (by rw [Nat.pow_succ] at r;omega)]

def value (f : ℕ → ℕ → ℕ) (z v : ℕ) := word f z v v

lemma accurate (f : ℕ → ℕ → ℕ) (z : ℕ) (r : v<2^t) :
    value f z v=word f z t v := by
  unfold value
  rw [coherent (n:=t) f z Nat.lt_two_pow_self,add_comm]
  exact (coherent (n:=v) f z r).symm

theorem peel (a : f 0 z=z) (v : ℕ) :
    value f z v=f (v%2) (value f z (v/2)) := by
  have h : v<2^(v+1) := lt_trans (Nat.lt_succ_self v) Nat.lt_two_pow_self
  rw [accurate f z h,word]
  split
  next e =>
    have : v=0 := by simpa using e
    simp [this,value,word,a]
  rw [←accurate f z (show v/2<2^v from lt_of_le_of_lt (Nat.div_le_self v 2) Nat.lt_two_pow_self)]

def left (G : Graph) (b c : ℕ) := (G.delta >>> (4*c+2*b)) % 4
def edge (G : Graph) (i b : ℕ) := (G.rows >>> ((2*i+b)*G.n)) &&& (2^G.n-1)

def scan (G : Graph) (b mask : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => (if edge G i b &&& mask == 0 then 0 else 2^i) ||| scan G b mask i

def pre (G : Graph) (b mask : ℕ) := scan G b mask G.n

lemma common {a c : ℕ} : (a &&& c ≠ 0) ↔ ∃ j, a.testBit j=true ∧ c.testBit j=true := by
  constructor
  · intro h
    by_contra! r
    apply h
    apply Nat.eq_of_testBit_eq
    intro j
    cases e : a.testBit j
    · simp [e]
    simp [e,r _ e]
  rintro ⟨j,m,l⟩ e
  have h := congrArg (fun x : ℕ => x.testBit j) e
  simp [m,l] at h

lemma scanned : (scan G b v n).testBit i = true ↔ i<n ∧ edge G i b &&& v ≠ 0 := by
  induction n with
  | zero => simp [scan]
  | succ n ih =>
    rw [scan,Nat.testBit_or,Bool.or_eq_true,ih]
    by_cases h : n=i
    · subst i
      by_cases e : edge G n b &&& v=0 <;> simp [e]
    have s : (if edge G n b &&& v == 0 then 0 else 2^n).testBit i=false := by
      split
      · simp
      exact Nat.testBit_two_pow_of_ne h
    rw [s]
    simp only [Bool.false_eq_true,false_or,show i<n+1 ↔ i<n by omega]

lemma entry : (pre G b v).testBit i=true ↔
    i<G.n ∧ ∃ j, j<G.n ∧ (edge G i b).testBit j=true ∧ v.testBit j=true := by
  rw [pre,scanned,common]
  constructor
  · rintro ⟨h,j,u,w⟩
    have l := u
    simp only [edge,Nat.testBit_and,Nat.testBit_two_pow_sub_one,
      Bool.and_eq_true,decide_eq_true_eq] at l
    exact ⟨h,j,l.2,u,w⟩
  rintro ⟨h,j,_,u,w⟩
  exact ⟨h,j,u,w⟩

#print axioms peel
#print axioms entry
end SmallRun.Regular
