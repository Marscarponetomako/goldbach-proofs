import RegularCheck
namespace SmallRun.Regular
open Sesame7Cuts NoRay Sensitive
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 4800000

variable {G : Graph} {k i j l r q v : ℕ} {U : Table} {x y : View}

def use (k : ℕ) (G : Graph) (q l r : ℕ) : Prop :=
  (vec G r).testBit (node k (cls G l) q)=true

lemma backOne (h : Closed k G U) (hi : i<2*k) (ep : i=2*q+r%2) (ev : v=U i)
    (hv : v<4*k) (step :
      if sendR v != G.rev then use k G (v/4) (2*l+v%2) (r/2)
      else use k G (v/4) (l/2) (4*(r/2)+2*(v%2)+l%2)) : use k G q l r := by
  have c := h.moves i hi
  have ix : i/2=q := by omega
  have io : i%2=r%2 := by omega
  rw [←ev,legal,ite_eq_right (by omega : ¬4*k ≤ v),ix,io] at c
  apply (newVec h r).mpr
  refine ⟨nodeBound h (classBound h _) (by omega),?_⟩
  split at step
  next hr =>
    rw [ite_eq_left hr] at c
    have cu := each c (classBound h l)
    unfold use at step
    rw [newClass h l (show v%2<2 by omega)] at step
    exact ⟨_,((newVec h (r/2)).mp step).1,cu,step⟩
  next hr =>
    rw [ite_eq_right hr] at c
    have cu := each (each c (classBound h (l/2))) (show l%2 < 2 by omega)
    let w := 4*(r/2)+2*(v%2)+l%2
    obtain ⟨_,m,ml,mok,ms⟩ := (newVec h w).mp step
    obtain ⟨_,a,al,aok,aw⟩ := (newVec h (w/2)).mp ms
    have cl : left G (l%2) (cls G (l/2))=cls G l := by
      rw [←newClass h (l/2) (show l%2 < 2 by omega),show 2*(l/2)+l%2=l by omega]
    rw [cl] at cu
    rw [show w%2=l%2 by unfold w;omega] at mok
    rw [show w/2%2=v%2 by unfold w;omega] at aok
    rw [show w/2/2=r/2 by unfold w;omega] at aw
    exact ⟨a,al,rowSpec cu ml mok aok,aw⟩

def lx (b : Bool) (x : View) := if b then x.r/2 else x.l
def rx (b : Bool) (x : View) := if b then 2*x.l+x.r%2 else x.r
def accepts (k : ℕ) (G : Graph) (x : View) :=
  use k G x.q (lx G.rev x) (rx G.rev x)

lemma oriented (y : View) (b : Bool) (v : ℕ) :
    let l := lx b y
    let r := rx b y
    let z := go y v
    z.q = v/4 ∧ (slot y=2*y.q+r%2) ∧
    (if sendR v != b then lx b z=2*l+v%2 ∧ rx b z=r/2
     else lx b z=l/2 ∧ rx b z=4*(r/2)+2*(v%2)+l%2) := by
  dsimp only
  cases b <;> cases a : sendR v <;> simp [lx,rx,go,slot,a] <;>omega

theorem inheritAt (h : Closed k G U) (hi : slot x < 2*k) (hv : U (slot x)<4*k)
    (s : accepts k G (go x (U (slot x)))) : accepts k G x := by
  let v := U (slot x)
  obtain ⟨q,r,t⟩ := oriented x G.rev v
  unfold accepts at s ⊢
  apply backOne h hi r (v:=v) rfl hv
  rw [q] at s
  split
  next e =>
    rw [ite_eq_left e] at t
    rw [t.1,t.2] at s
    exact s
  next e =>
    rw [ite_eq_right e] at t
    rw [t.1,t.2] at s
    exact s

inductive Runs (k : ℕ) (U : Table) (start : View) : View → Prop where
  | base : Runs k U start start
  | next {x : View} : Runs k U start x → slot x < 2*k → U (slot x)<4*k →
      Runs k U start (go x (U (slot x)))

theorem backwards (h : Closed k G U) (r : Runs k U x y) :
    accepts k G y → accepts k G x := by
  induction r with
  | base => exact id
  | next _ hi hv ih => exact fun a => ih (inheritAt h hi hv a)

#print axioms backwards
end SmallRun.Regular
