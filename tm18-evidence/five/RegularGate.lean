import RegularTasks
namespace SmallRun.Regular
open Sesame7Cuts NoRay Sensitive
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 4800000

/-! No assumptions about the provenance of any witness or the correctness of
the search that generated it. The lookup tree can be arbitrary. -/

inductive Hints where
  | no
  | show3 (x y z : ℕ)
  | fork (pivot : ℕ) (lt ge : Hints)

def tag (A : Table) : ℕ :=
  A 1 * 65536 + A 3 * 4096 + A 5 * 256 + A 6 * 16 + A 7

def deny (A : Table) : Hints → Bool
  | .no => false
  | .show3 x y z => reject 4 0 A x && reject 4 2 A y && reject 4 3 A z
  | .fork a l r => if tag A < a then deny A l else deny A r

def finish4 (H : Hints) : ℕ → Table → Bool
  | 0,A => !(back 4 A 0 59 7 ⟨1,1,14,0⟩) || deny A H
  | n+1,A =>
    if 16 < A n then every 16 (fun v => finish4 H n (revise A n v))
    else finish4 H n A

def check4 (H : Hints) : ℕ → Table → View → List View → Bool
  | 0,A,x,hist => flagged x hist x.h x.h || finish4 H 8 A
  | d+1,A,x,hist =>
    flagged x hist x.h x.h ||
    (let j := slot x
     let v := A j
     if v < 16 then check4 H d A (go x v) (x::hist)
     else if v==16 then true
     else every 16 (fun w => check4 H d (revise A j w) (go x w) (x::hist)))

def block (A : Table) (H : Hints) := check4 H 16 A ⟨0,0,0,0⟩ []

structure Hope (U : Table) : Prop where
  stop : U 2=16
  ok : ∀ i, i≠2 → U i<16
  starts : ∃ V, Launch 4 U V 16
  endp : passes 4 U
  entry : ∃ e, e<4 ∧ e≠1 ∧ required 4 U e

def dead (A : Table) : Prop := ∀ U : Table, Hope U → agrees 4 U A → False

variable {A U : Table} {H : Hints} {i n d : ℕ}

lemma denyFalse (h : Hope U) (eq : ∀ i < 8, U i=A i) : deny A H ≠ true := by
  induction H with
  | no => simp [deny]
  | fork a l r il ir => rw [deny];split <;>assumption
  | show3 x y z =>
    rw [Ne,deny,Bool.and_eq_true,Bool.and_eq_true]
    rintro ⟨⟨hx,hy⟩,hz⟩
    obtain ⟨e,a,b,w⟩ := h.entry
    rcases (show e=0 ∨ e=2 ∨ e=3 by omega) with rfl|rfl|rfl
    · exact rejected eq hx w
    · exact rejected eq hy w
    · exact rejected eq hz w

lemma survive4 (h : Hope U) (co : agrees 4 U A) (f : A 2=16)
    (seen : ∀ i, n ≤ i → i<8 → A i ≤ 16) : finish4 H n A ≠ true := by
  induction n generalizing A with
  | zero =>
    have eq : ∀ i < 8, U i=A i := fun i hi => co i (seen i (by omega) hi)
    rw [finish4,h.endp A eq,Bool.not_true,Bool.false_or]
    exact denyFalse h eq
  | succ n ih =>
    rw [finish4]
    split
    next bigger =>
      have ne : n≠2 := by rintro rfl;omega
      intro b
      apply ih (patch co n) (by simp [revise,ne,f]) _ (each b (h.ok n ne))
      intro i hi l
      by_cases w : n=i
      · subst i;simpa [revise] using (h.ok n ne).le
      simp only [revise,beq_iff_eq,w,↓reduceIte]
      exact seen i (by omega) l
    next small =>
      apply ih co f
      intro i hi l
      by_cases w : n=i
      · subst i;omega
      exact seen i (by omega) l

lemma covers4 {V : ℕ → View} (F : Launch 4 U V 16) (h : Hope U)
    (co : agrees 4 U A) (f : A 2=16) (lim : i+d=16) :
    check4 H d A (V i) (history V i) ≠ true := by
  induction d generalizing i A with
  | zero =>
    rw [check4,F.free i (by omega),Bool.false_or]
    exact survive4 h co f (fun _ _ _ => by omega)
  | succ d ih =>
    have r : i<16 := by omega
    have act := F.live i r
    have go' := F.step i r
    rw [check4,F.free i r.le,Bool.false_or]
    dsimp only
    by_cases b : A (slot (V i)) < 16
    · rw [ite_eq_left b,←co _ b.le,←go']
      exact ih co f (i:=i+1) (by omega)
    rw [ite_eq_right b]
    have ne : A (slot (V i))≠16 := by
      intro eq
      have e := co _ eq.le
      omega
    rw [ite_eq_right (show ¬ (A (slot (V i)) == 16)=true by simpa)]
    intro u
    have x := each u act
    rw [←go'] at x
    have e : slot (V i)≠2 := by intro eq;rw [eq,h.stop] at act;omega
    exact ih (patch co _) (by simp [revise,e,f]) (i:=i+1) (by omega) x

theorem closeBlock (A : Table) (H : Hints) (f : A 2=16) (done : block A H=true) :
    dead A := by
  intro U h co
  obtain ⟨V,F⟩ := h.starts
  rw [block,←F.init] at done
  exact covers4 F h co f (i:=0) (d:=16) rfl done

theorem cases16 (A : Table) (i : ℕ) (e : i≠2)
    (b0 : dead (revise A i 0)) (b1 : dead (revise A i 1))
    (b2 : dead (revise A i 2)) (b3 : dead (revise A i 3))
    (b4 : dead (revise A i 4)) (b5 : dead (revise A i 5))
    (b6 : dead (revise A i 6)) (b7 : dead (revise A i 7))
    (b8 : dead (revise A i 8)) (b9 : dead (revise A i 9))
    (b10 : dead (revise A i 10)) (b11 : dead (revise A i 11))
    (b12 : dead (revise A i 12)) (b13 : dead (revise A i 13))
    (b14 : dead (revise A i 14)) (b15 : dead (revise A i 15)) : dead A := by
  intro U h co
  have u : dead (revise A i (U i)) := by
    have := h.ok i e
    interval_cases (U i) <;> assumption
  exact u U h (patch co _)

#print axioms closeBlock
#print axioms cases16
end SmallRun.Regular
