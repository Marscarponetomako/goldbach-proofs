import RegularMotion
namespace SmallRun.Regular
open Sesame7Cuts NoRay Sensitive
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 4800000

/-! Five mandatory behaviours in the original specification. The boot state
is labelled 0, the halt state 1. The pair entry is an independent variable e. -/

def src (e : ℕ) : ℕ → View
  | 0 => ⟨e,0,59,0⟩
  | 1 => ⟨0,0,0,0⟩
  | 2 => ⟨e,0,119,0⟩
  | 3 => ⟨e,0,503,0⟩
  | _ => ⟨e,0,123,0⟩

def dst (e : ℕ) : ℕ → View
  | 0 => ⟨1,1,14,0⟩
  | 1 => ⟨e,0,119,0⟩
  | 2 => ⟨e,0,479,0⟩
  | 3 => ⟨e,0,507,0⟩
  | _ => ⟨1,1,30,0⟩

def required (k : ℕ) (U : Table) (e : ℕ) :=
  ∀ j, ∃ h, Runs k U (src e j) {dst e j with h:=h}

def inspect (k : ℕ) (G : Graph) (v : View) : Bool :=
  (word (pre G) G.zero 9 (rx G.rev v)).testBit
    (node k (word (left G) 0 9 (lx G.rev v)) v.q)

def cert (k e j : ℕ) (G : Graph) (A : Table) : Bool :=
  valid k G A && inspect k G (dst e j) && !(inspect k G (src e j))

variable {k e j : ℕ} {G : Graph} {A U : Table} {v : View}

lemma inspected (L : v.l≤1) (R : v.r<512) :
    inspect k G v=true ↔ accepts k G v := by
  have l : lx G.rev v < 2^9 := by unfold lx;split <;>omega
  have r : rx G.rev v < 2^9 := by unfold rx;split <;>omega
  unfold inspect accepts use vec cls
  rw [accurate _ _ l,accurate _ _ r]

lemma endpoints (e j : ℕ) :
    (src e j).l≤1 ∧ (src e j).r<512 ∧ (dst e j).l≤1 ∧ (dst e j).r<512 := by
  match j with
  | 0 | 1 | 2 | 3 | _+4 => simp [src,dst]

theorem excludes (eq : ∀ i<2*k, U i=A i) (ok : cert k e j G A=true) :
    ¬required k U e := by
  intro r
  obtain ⟨t,T⟩ := r j
  obtain ⟨a,b,c,d⟩ := endpoints e j
  simp only [cert,Bool.and_eq_true,Bool.not_eq_true'] at ok
  have vr := validate eq ok.1.1
  have w : accepts k G {dst e j with h:=t} := (inspected c d).mp ok.1.2
  have p := (inspected a b).mpr (backwards vr T w)
  exact Bool.false_ne_true (ok.2.symm.trans p)

/-- Numeric packing only decodes an untrusted proposed certificate. -/
def unpack (m : ℕ) : Graph :=
  ⟨m/8%2==1,m/16%4,m/64%32,m/2048%4096,m/17592186044416,m/8388608%2097152⟩

def reject (k e : ℕ) (A : Table) (m : ℕ) := cert k e (m%8) (unpack m) A

theorem rejected (eq : ∀ i<2*k, U i=A i) {m : ℕ} (ok : reject k e A m=true) :
    ¬required k U e := excludes eq ok

#print axioms rejected
end SmallRun.Regular
