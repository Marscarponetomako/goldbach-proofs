import Mathlib.Tactic.NormNum.Prime
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Fin
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Block

-- BEGIN RayDense
/- One colour class meets arbitrary large collections of translated rows:
many cells with the same total, without any assumptions on the row set. -/
namespace CrossRay
open Finset
set_option autoImplicit false
set_option maxHeartbeats 3200000

open Classical in
def ThickColumn (V : Set ℕ) : Prop :=
  ∀ U : Set ℕ, U.Infinite → ∀ m : ℕ,
    ∃ (z : ℕ) (a b : Fin m → ℕ), Function.Injective a ∧
       ∀ i, a i ∈ U ∧ b i ∈ V ∧ a i + b i = z

open Classical in
lemma thick_of_frequency {V : Set ℕ} (k : ℕ)
    (H : ∀ m : ℕ, ∃ t > m, t < ((range (k*t+1)).filter fun i => i ∈ V).card) :
    ThickColumn V := by
  classical
  intro U h m
  obtain ⟨X,sub,sz⟩ := h.exists_subset_card_eq ((k+2)*m+1)
  obtain ⟨t,tbig,c⟩ := H (X.sup id)
  let Y := (range (k*t+1)).filter fun i => i ∈ V
  let Z := range ((k+2)*t)
  have bounded : ∀ p ∈ X ×ˢ Y, p.1+p.2 ∈ Z := by
    intro p hp
    obtain ⟨a,b⟩ := mem_product.mp hp
    have q : p.1 ≤ X.sup id := le_sup (f:=id) a
    have s := mem_range.mp (mem_filter.mp b).1
    unfold Z
    rw [mem_range,Nat.add_mul]
    omega
  have big : Z.card * m < (X ×ˢ Y).card := by
    rw [card_product,sz,card_range]
    have e : t < Y.card := c
    calc
      _ = (k+2)*m*t := by ring
      _ ≤ (k+2)*m*Y.card := Nat.mul_le_mul_left _ e.le
      _ < _ := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by omega)
  obtain ⟨z,_,high⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
        (f:=fun p : ℕ × ℕ => p.1+p.2) bounded big
  let W := (X ×ˢ Y).filter fun p => p.1+p.2=z
  let e : Fin m ↪ ↥W := (Fin.castLEEmb (show m ≤ W.card from high.le)).trans
    W.equivFin.symm.toEmbedding
  have data (i : Fin m) := mem_filter.mp (e i).property
  refine ⟨z,fun i => (e i).val.1,fun i => (e i).val.2,?_,?_⟩
  · intro i j eq
    have hi : (e i).val.1+(e i).val.2=z := (data i).2
    have hj : (e j).val.1+(e j).val.2=z := (data j).2
    change (e i).val.1=(e j).val.1 at eq
    apply e.injective
    apply Subtype.ext
    exact Prod.ext eq (by omega)
  intro i
  obtain ⟨a,b⟩ := mem_product.mp (data i).1
  exact ⟨sub a,(mem_filter.mp b).2,(data i).2⟩

lemma thick_color {α : Type} [Fintype α] (color : ℕ → α) :
    ∃ v : α, ThickColumn {i | color i=v} := by
  classical
  let k := Fintype.card α
  have big (t : ℕ) : ∃ c, t < ((range (k*t+1)).filter fun i => color i=c).card := by
    obtain ⟨v,_,h⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (s:=range (k*t+1)) (t:=univ) (f:=color) (n:=t) (fun _ _ => mem_univ _)
      (by simpa only [card_univ,card_range] using Nat.lt_succ_self (k*t))
    exact ⟨v,h⟩
  choose c freq using big
  obtain ⟨v,inf⟩ := Finite.exists_infinite_fiber c
  refine ⟨v,thick_of_frequency k ?_⟩
  intro m
  have H : Set.Infinite {t | c t=v} := Set.infinite_coe_iff.mp inf
  obtain ⟨t,e,h⟩ := H.exists_gt m
  change c t=v at e
  subst v
  exact ⟨t,h,freq t⟩

theorem ThickColumn.infinite {V : Set ℕ} (H : ThickColumn V) : V.Infinite := by
  intro fin
  obtain ⟨z,a,b,inj,out⟩ := H _ Set.infinite_univ (fin.toFinset.card+1)
  let F : Fin (fin.toFinset.card+1) → ↥(fin.toFinset) :=
    fun i => ⟨b i,fin.mem_toFinset.mpr (out i).2.1⟩
  have e : Function.Injective F := by
    intro i j same
    have e : b i=b j := congrArg Subtype.val same
    have hi := (out i).2.2
    have hj := (out j).2.2
    exact inj (by omega)
  have le := Fintype.card_le_of_injective _ e
  simp at le
#print axioms thick_color
end CrossRay

-- BEGIN RayMotor

namespace CrossRay.Motor
open Finset
set_option autoImplicit false
set_option maxHeartbeats 2500000
variable {α σ : Type} {d i j : ℕ} (z : σ) (tick : α → α) (init : α)

-- z is used only to complete finite lists to arbitrary total functions.
def atTime (w : List σ) (i : ℕ) := w[i]?.getD z
def panel (d : ℕ) (w : List σ) (i : ℕ) : Fin d → σ :=
  fun k => atTime z w (i+k.val)

lemma existing (w : List σ) (h : i < w.length) : atTime z w i=w[i] := by
  simp [atTime,List.getElem?_eq_getElem h]

abbrev Chip (α σ : Type) (d : ℕ) := α × (Fin d → σ)
abbrev Table (α σ : Type) (d : ℕ) := Chip α σ d → σ
abbrev Engine (α σ : Type) (d : ℕ) := (Fin d → σ) × Table α σ d

def key (d : ℕ) (w : List σ) (i : ℕ) : Chip α σ d :=
  (tick^[i] init,panel z d w i)

def Conflict (d : ℕ) (w : List σ) :=
  ∃ i j : ℕ, i+d < w.length ∧ j+d < w.length ∧
    key z tick init d w i = key z tick init d w j ∧
    atTime z w (i+d) ≠ atTime z w (j+d)

def move (P : Table α σ d) (x : Chip α σ d) : Chip α σ d :=
  (tick x.1,fun k => if h : k.val+1 < d then x.2 ⟨k.val+1,h⟩ else P x)

def emit (E : Engine α σ d) (t : ℕ) : σ :=
  if h : t < d then E.1 ⟨t,h⟩ else
    E.2 ((move tick E.2)^[t-d] (init,E.1))

theorem drive [Fintype α] [Fintype σ] (E : Engine α σ d) :
    (Set.range (fun t : ℕ => fun j : ℕ => emit tick init E (t+j))).Finite := by
  let f := fun t : ℕ => fun j : ℕ => emit tick init E (t+j)
  let g := fun x : Chip α σ d => fun j : ℕ => E.2 ((move tick E.2)^[j] x)
  apply (((Set.finite_Iio d).image f).union (Set.finite_range g)).subset
  rintro _ ⟨t,rfl⟩
  by_cases h : t < d
  · exact .inl ⟨t,h,rfl⟩
  right
  refine ⟨(move tick E.2)^[t-d] (init,E.1),?_⟩
  funext j
  dsimp only [g,emit]
  rw [dite_eq_right (show ¬t+j < d by omega),show t+j-d=j+(t-d) by omega,
    Function.iterate_add_apply]

lemma tableFor (w : List σ) (free : ¬ Conflict z tick init d w) :
    ∃ P : Table α σ d, ∀ i, i+d < w.length →
       P (key z tick init d w i) = atTime z w (i+d) := by
  classical
  have get (x : Chip α σ d) :
      ∃ v, ∀ i, i+d < w.length → key z tick init d w i=x → v=atTime z w (i+d) := by
    by_cases h : ∃ j, j+d < w.length ∧ key z tick init d w j=x
    · obtain ⟨j,p,e⟩ := h
      exact ⟨atTime z w (j+d),fun i hi u => by
        by_contra ne
        exact free ⟨j,i,p,hi,e.trans u.symm,ne⟩⟩
    exact ⟨z,fun i hi e => (h ⟨i,hi,e⟩).elim⟩
  choose P ok using get
  exact ⟨P,fun i hi => ok _ i hi rfl⟩

lemma advance (w : List σ) (P : Table α σ d)
    (step : ∀ i, i+d < w.length → P (key z tick init d w i) = atTime z w (i+d))
    (hi : i+d < w.length) :
    move tick P (key z tick init d w i) = key z tick init d w (i+1) := by
  unfold move
  refine Prod.ext ?_ ?_
  · exact (Function.iterate_succ_apply' tick i init).symm
  funext k
  dsimp only [key,panel]
  split
  · rename_i h
    simp only [show i+(k.val+1)=i+1+k.val by omega]
  · rename_i h
    change P (key z tick init d w i) = atTime z w (i+1+k.val)
    rw [step _ hi,show i+1+k.val=i+d by omega]

lemma build (w : List σ) (free : ¬ Conflict z tick init d w) :
    ∃ E : Engine α σ d, ∀ t (h : t < w.length), w[t]=emit tick init E t := by
  obtain ⟨P,e⟩ := tableFor z tick init w free
  have loop (i : ℕ) (h : i+d < w.length) :
      (move tick P)^[i] (init,panel z d w 0) = key z tick init d w i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply',ih (by omega), advance z tick init w P e (by omega)]
  refine ⟨(panel z d w 0,P),?_⟩
  intro t h
  rw [←existing z w h]
  unfold emit
  split
  · simp [panel]
  · rename_i ht
    dsimp only
    rw [loop _ (by omega),e _ (by omega),Nat.sub_add_cancel (by omega)]
#print axioms drive
#print axioms build
end CrossRay.Motor

-- BEGIN RayHankel

/- A rank witness for a partially specified Hankel matrix. The known triangle
fixes the determinant of a particular row difference. Arbitrary values in
all cells outside the finite-word observation interval are permitted. -/
namespace CrossRay.Motor
open Finset
set_option autoImplicit false
set_option maxHeartbeats 4200000
variable {α σ : Type} {K : Type} [Field K]
      {z : σ} {w : List σ} {d i j : ℕ} {tick : α → α} {init : α}

def Fits [DecidableEq σ] (w : List σ) (c : σ) (d : ℕ)
    (H : Matrix (Fin w.length) (Fin (d+1)) K) : Prop :=
  ∀ (a : Fin w.length) (b : Fin (d+1)) (h : a.val+(d-b.val)<w.length),
    H a b = if w[a.val+(d-b.val)] = c then 1 else 0

def board [DecidableEq σ] (K : Type) [Field K] (w : List σ) (c : σ) (d : ℕ) :
    Matrix (Fin w.length) (Fin (d+1)) K :=
  Matrix.of fun a b => if atTime c w (a.val+(d-b.val))=c then 1 else 0

lemma board_fits [DecidableEq σ] (K : Type) [Field K] (w : List σ) (c : σ) (d : ℕ) :
    Fits w c d (board K w c d) := by
  intro a b h
  simp only [board,Matrix.of_apply,existing c _ h]

def passage {n : ℕ} (K : Type) [Field K] (p q : Fin (d+1) → Fin n) :
    Matrix (Fin (d+1)) (Fin n) K :=
  Matrix.of fun i x => (if x=p i then 1 else 0) - (if x=q i then 1 else 0)

lemma passage_mul {n : ℕ} (p q : Fin (d+1) → Fin n)
    (H : Matrix (Fin n) (Fin (d+1)) K) (a b) :
    (passage K p q * H) a b=H (p a) b-H (q a) b := by
  simp [passage,Matrix.mul_apply,sub_mul,ite_mul,sum_sub_distrib]

def Full [DecidableEq σ] (w : List σ) (c : σ) (d : ℕ) :=
  ∀ (K : Type) [Field K] (H : Matrix (Fin w.length) (Fin (d+1)) K),
    Fits w c d H → H.rank=d+1

lemma minimum [DecidableEq σ] (I : i+d < w.length) (J : j+d < w.length)
    (history : panel z d w i=panel z d w j)
    (diff : atTime z w (i+d) ≠ atTime z w (j+d)) :
    Full w (atTime z w (i+d)) d := by
  intro K inst H fit
  let p : Fin (d+1) → Fin w.length := fun a => ⟨i+a.val,by omega⟩
  let q : Fin (d+1) → Fin w.length := fun a => ⟨j+a.val,by omega⟩
  let C := passage K p q
  let c := atTime z w (i+d)
  have obsI (a b : Fin (d+1)) (le : a.val ≤ b.val) :
      H (p a) b = (if atTime z w (i+(a.val+(d-b.val)))=c then 1 else 0) := by
    have ok : (p a).val+(d-b.val) < w.length := by simp only [p];omega
    rw [fit (p a) b ok,←existing z w ok]
    simp only [c,p,Nat.add_assoc]
  have obsJ (a b : Fin (d+1)) (le : a.val ≤ b.val) :
      H (q a) b = (if atTime z w (j+(a.val+(d-b.val)))=c then 1 else 0) := by
    have ok : (q a).val+(d-b.val) < w.length := by simp only [q];omega
    rw [fit (q a) b ok,←existing z w ok]
    simp only [c,q,Nat.add_assoc]
  have tri : (C * H).IsLowerTriangular := by
    intro a b h
    change a.val < b.val at h
    have same : atTime z w (i+(a.val+(d-b.val)))=atTime z w (j+(a.val+(d-b.val))) :=
      congrFun history ⟨a.val+(d-b.val),by omega⟩
    rw [show C=passage K p q from rfl,passage_mul,obsI _ _ h.le,obsJ _ _ h.le,same,sub_self]
  have diag (a : Fin (d+1)) : (C*H) a a=1 := by
    rw [show C=passage K p q from rfl,passage_mul,obsI _ _ le_rfl,obsJ _ _ le_rfl,
        show a.val+(d-a.val)=d by omega]
    simp [c,Ne.symm diff]
  have det : (C*H).det=1 := by
    rw [Matrix.det_of_isLowerTriangular _ tri]
    simp [diag]
  have L := Matrix.rank_of_det_ne_zero (show (C*H).det ≠ 0 by simp [det])
  have h := (Matrix.rank_mul_le_right C H)
  have b := H.rank_le_card_width
  rw [L,Fintype.card_fin] at h
  rw [Fintype.card_fin] at b
  exact le_antisymm b h

theorem consequence [DecidableEq σ] (bad : Conflict z tick init d w) :
    ∃ c, Full w c d := by
  obtain ⟨i,j,I,J,E,D⟩ := bad
  exact ⟨_,minimum I J (Prod.mk.inj E).2 D⟩

#print axioms board_fits
#print axioms minimum
#print axioms consequence
end CrossRay.Motor


-- From Sesame7PairCrossingLower
-- Sesame7, Discussion #9250, comment 20678728. Shared under Apache-2.0.
-- https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/9250#discussioncomment-20678728
-- Local change: narrow the Mathlib import to the module used by the proof.

/-!
Crossing sequences for the *specified* Goldbach pair updates (Discussion #9250).
The final head can be anywhere. No restriction on the controller, orientation of
the arithmetic kernel, intermediate entries, or choice of a blank-tape start.

Classical background: F. C. Hennie, One-tape, off-line Turing machine computations
(1965). Related formal work in this repository: TmSoundLengthCrossingLogs.
The splice below is for nonterminal paths with a prescribed relative output.
-/

namespace Sesame7Cuts
set_option autoImplicit false
set_option maxHeartbeats 1200000

abbrev Tape := ℤ → Bool
abbrev Machine (σ : Type) := σ → Option (Bool × Bool × σ) × Option (Bool × Bool × σ)
variable {σ : Type}

structure Point (σ : Type) where
  q : σ
  h : ℤ
  t : Tape

abbrev Log (σ : Type) := List (ℤ × σ)

def cell (M : Machine σ) (x : Point σ) :=
  if x.t x.h then (M x.q).2 else (M x.q).1

def Jump (M : Machine σ) (x y : Point σ) : Prop :=
  ∃ w r : Bool, cell M x = some (w,r,y.q) ∧
    y.h = x.h + (if r then 1 else -1) ∧
    ∀ i, y.t i = if i = x.h then w else x.t i

def ed (x y : Point σ) := (max x.h y.h, y.q)

inductive Path (M : Machine σ) : Point σ → Log σ → Point σ → Prop where
| nil (x : Point σ) : Path M x [] x
| more {x y z : Point σ} {l : Log σ} :
    Jump M x y → Path M y l z → Path M x (ed x y :: l) z

def word (a : ℤ) (l : Log σ) : List σ :=
  l.filterMap fun e => if e.1 = a then some e.2 else none

@[simp] lemma word_nil (a : ℤ) : word a ([] : Log σ) = [] := rfl

lemma word_cons (a : ℤ) (e : ℤ × σ) (l : Log σ) :
    word a (e :: l) = if e.1 = a then e.2 :: word a l else word a l := by
  by_cases h : e.1 = a <;> simp [word, h]

def joinT (b : ℤ) (u v : Tape) : Tape := fun i => if i < b then u i else v i

def join (b : ℤ) (x y : Point σ) : Point σ :=
  if x.h < b then ⟨x.q,x.h,joinT b x.t y.t⟩ else ⟨y.q,y.h,joinT b x.t y.t⟩

def synced (b : ℤ) (x y : Point σ) : Prop := x.h < b ↔ y.h < b

variable {M : Machine σ} {a b : ℤ} {x y u v : Point σ}

lemma Jump.adj (e : Jump M x y) : y.h = x.h+1 ∨ y.h = x.h-1 := by
  obtain ⟨_,r,_,h,_⟩ := e
  cases r <;> simp_all [sub_eq_add_neg]

lemma Jump.away (e : Jump M x y) (h : (ed x y).1 ≠ b) : synced b x y := by
  have := e.adj
  unfold synced
  change max x.h y.h ≠ b at h
  omega

lemma Jump.over (e : Jump M x y) (h : (ed x y).1 = b) :
    (x.h = b-1 ∧ y.h = b) ∨ (x.h = b ∧ y.h = b-1) := by
  have := e.adj
  change max x.h y.h = b at h
  omega

lemma Jump.same (e : Jump M x y) {i : ℤ} (h : i ≠ x.h) : y.t i = x.t i := by
  obtain ⟨_,_,_,_,f⟩ := e
  simp [f,h]

lemma Jump.left (e : Jump M x y) (b : ℤ) (v : Point σ) (hx : x.h < b) (hy : y.h < b) :
    Jump M (join b x v) (join b y v) ∧ ed (join b x v) (join b y v) = ed x y := by
  obtain ⟨w,r,hh,hp,ht⟩ := e
  simp only [join,ite_eq_left hx,ite_eq_left hy]
  refine ⟨⟨w,r,?_,hp,?_⟩,rfl⟩
  · simpa [cell,joinT,hx] using hh
  · intro i
    by_cases hi : i < b
    · simp [joinT,hi,ht]
    · have h : i ≠ x.h := by omega
      simp [joinT,hi,h]

lemma Jump.right (e : Jump M u v) (x : Point σ) (hx : ¬ x.h < b)
    (hu : ¬ u.h < b) (hv : ¬ v.h < b) (ha : a < b) :
    Jump M (join b x u) (join b x v) ∧ (ed (join b x u) (join b x v)).1 ≠ a := by
  obtain ⟨w,r,hh,hp,ht⟩ := e
  simp only [join,ite_eq_right hx]
  refine ⟨⟨w,r,?_,hp,?_⟩,?_⟩
  · simpa [cell,joinT,hu] using hh
  · intro i
    by_cases hi : i < b
    · have h : i ≠ u.h := by omega
      simp [joinT,hi,h]
    · simp [joinT,hi,ht]
  · change max u.h v.h ≠ a
    omega

lemma Jump.meet (e : Jump M x y) (f : Jump M u v) (sy : synced b x u)
    (h : (ed x y).1 = b) (k : (ed u v).1 = b) (hs : y.q = v.q) :
    synced b y v ∧ Jump M (join b x u) (join b y v) ∧
    (ed (join b x u) (join b y v)).1 = b := by
  have H := e.over h
  have K := f.over k
  unfold synced at *
  have ep : x.h = u.h := by omega
  have eq : y.h = v.h := by omega
  have hf : join b y v = ⟨y.q,y.h,joinT b y.t v.t⟩ := by
    unfold join
    split
    · rfl
    · rw [hs,eq]
  refine ⟨by omega,?_,?_⟩
  · rw [hf]
    by_cases l : x.h < b
    · obtain ⟨w,r,hc,hh,ht⟩ := e
      rw [join,ite_eq_left l]
      refine ⟨w,r,by simpa [cell,joinT,l] using hc,hh,?_⟩
      intro i
      by_cases hi : i < b
      · simp [joinT,hi,ht]
      · have hx : i ≠ x.h := by omega
        have hu : i ≠ u.h := by omega
        simp [joinT,hi,hx,f.same hu]
    · obtain ⟨w,r,hc,hh,ht⟩ := f
      have g : ¬ u.h < b := by omega
      rw [join,ite_eq_right l]
      refine ⟨w,r,by simpa [cell,joinT,g,hs] using hc,by simpa [eq] using hh,?_⟩
      intro i
      by_cases hi : i < b
      · have hx : i ≠ x.h := by omega
        have hu : i ≠ u.h := by omega
        simp [joinT,hi,hu,e.same hx]
      · simp [joinT,hi,ht]
  · rw [hf]
    simp [ed, join, ep]
    split <;> simp <;> omega

lemma Path.peel {l : Log σ} (p : Path M x l y) (b : ℤ) :
    (∃ z l', l = ed x z :: l' ∧ Jump M x z ∧ Path M z l' y ∧ (ed x z).1 ≠ b) ∨
    (x = y ∧ l = []) ∨
    (∃ z l', l = ed x z :: l' ∧ Jump M x z ∧ Path M z l' y ∧ (ed x z).1 = b) := by
  cases p with
  | nil => exact .inr (.inl ⟨rfl,rfl⟩)
  | @more _ m _ l e f =>
    by_cases h : (ed x m).1 = b
    · exact .inr (.inr ⟨m,l,rfl,e,f,h⟩)
    · exact .inl ⟨m,l,rfl,e,f,h⟩

/-- Synchronize two paths only on crossings, retaining the entire left transcript at a. -/
theorem splice {l r : Log σ} (h : a < b) (p : Path M x l y) (q : Path M u r v)
    (s : synced b x u) (c : word b l = word b r) :
    synced b y v ∧ ∃ t, Path M (join b x u) t (join b y v) ∧ word a t = word a l := by
  suffices ∀ N : ℕ, l.length + r.length ≤ N →
      synced b y v ∧ ∃ t, Path M (join b x u) t (join b y v) ∧ word a t = word a l from
    this _ le_rfl
  intro N
  induction N using Nat.strong_induction_on generalizing x u l r with
  | ind N ih =>
    intro bound
    rcases p.peel b with ⟨m,L,rfl,e,f,d⟩ | stopL
    · have cc : word b L = word b r := by simpa [word_cons,d] using c
      have sm := e.away d
      have sy : synced b m u := sm.symm.trans s
      obtain ⟨hv,t,g,w⟩ := ih (L.length+r.length) (by simp at bound; omega) f q sy cc le_rfl
      refine ⟨hv,?_⟩
      by_cases hx : x.h < b
      · obtain ⟨hs,hh⟩ := e.left b u hx (sm.mp hx)
        refine ⟨_, .more hs g,?_⟩
        simp only [hh,word_cons,w]
      · have hm := mt sm.mpr hx
        have he : join b x u = join b m u := by
          simp only [join,ite_eq_right hx,ite_eq_right hm]
          congr 1
          funext i
          by_cases hi : i < b
          · simp [joinT,hi,e.same (show i ≠ x.h by omega)]
          · simp [joinT,hi]
        have hn : (ed x m).1 ≠ a := by change max x.h m.h ≠ a; omega
        exact ⟨t,he.symm ▸ g,by simpa [word_cons,hn] using w⟩
    rcases q.peel b with ⟨m,R,rfl,e,f,d⟩ | stopR
    · have cc : word b l = word b R := by simpa [word_cons,d] using c
      have sm := e.away d
      have sy : synced b x m := s.trans sm
      obtain ⟨hv,t,g,w⟩ := ih (l.length+R.length) (by simp at bound; omega) p f sy cc le_rfl
      refine ⟨hv,?_⟩
      by_cases hu : u.h < b
      · have hx := s.mpr hu
        have he : join b x u = join b x m := by
          simp only [join,ite_eq_left hx]
          congr 1
          funext i
          by_cases hi : i < b
          · simp [joinT,hi]
          · simp [joinT,hi,e.same (show i ≠ u.h by omega)]
        exact ⟨t,he.symm ▸ g,w⟩
      · obtain ⟨hs,hh⟩ := e.right x (mt s.mp hu) hu (mt sm.mpr hu) h
        exact ⟨_, .more hs g,by simpa [word_cons,hh] using w⟩
    rcases stopL with ⟨rfl,rfl⟩ | ⟨m,L,rfl,e,f,d⟩ <;>
      rcases stopR with ⟨rfl,rfl⟩ | ⟨n,R,rfl,i,j,k⟩
    · exact ⟨s, [], .nil _, rfl⟩
    · simp [word_cons,k] at c
    · simp [word_cons,d] at c
    · simp only [word_cons,d,k,↓reduceIte,List.cons.injEq] at c
      obtain ⟨sm,hs,hh⟩ := e.meet i s d k c.1
      obtain ⟨hv,t,g,w⟩ := ih (L.length+R.length) (by simp at bound; omega) f j sm c.2 le_rfl
      exact ⟨hv,_, .more hs g,by simp [word_cons,hh,d,ne_of_gt h,w]⟩

def tr (d : ℤ) (x : Point σ) : Point σ := ⟨x.q,x.h+d,fun i => x.t (i-d)⟩

def shift (d : ℤ) (l : Log σ) : Log σ := l.map fun e => (e.1+d,e.2)

lemma shift_word (d a : ℤ) (l : Log σ) :
    word (a+d) (shift d l) = word a l := by
  induction l with
  | nil => rfl
  | cons e l ih => simp [shift,word_cons,show word (a+d) (l.map (fun e => (e.1+d,e.2))) = _ from ih]

lemma Path.translate {l : Log σ} (p : Path M x l y) (d : ℤ) :
    Path M (tr d x) (shift d l) (tr d y) := by
  induction p with
  | nil => exact .nil _
  | @more x y z l e _ ih =>
    have e' : Jump M (tr d x) (tr d y) := by
      obtain ⟨w,r,hc,hh,ht⟩ := e
      refine ⟨w,r,by simpa [cell,tr] using hc,?_,?_⟩
      · simp [tr,hh,add_right_comm]
      · intro i
        by_cases e : i = x.h + d <;> simp [tr,ht,sub_eq_iff_eq_add,e]
    simpa [ed,tr,shift,max_add_add_right] using Path.more e' ih

abbrev Config (σ : Type) := σ × Tape

def rel (x : Point σ) : Config σ := (x.q, fun i => x.t (i + x.h))

def step (M : Machine σ) (c : Config σ) : Option (Config σ) :=
  (if c.2 0 then (M c.1).2 else (M c.1).1).map fun (w,r,q) =>
    let d : ℤ := if r then 1 else -1
    (q, fun i => if i+d = 0 then w else c.2 (i+d))

def run (M : Machine σ) (c : Config σ) (n : ℕ) :=
  Nat.rec (motive := fun _ => Option (Config σ)) (some c)
    (fun _ p => p.bind (step M)) n

lemma run_add (M : Machine σ) (c : Config σ) (n m : ℕ) :
    run M c (n+m) = (run M c n).bind (fun x => run M x m) := by
  induction m with
  | zero => cases run M c n <;> simp [show ∀ x, run M x 0 = some x by intro x; rfl]
  | succ m ih =>
    change (run M c (n+m)).bind (step M) = _
    rw [ih]
    cases run M c n <;> rfl

lemma run_succ (M : Machine σ) (c : Config σ) (n : ℕ) :
    run M c (n+1) = (step M c).bind (fun y => run M y n) := by
  rw [Nat.add_comm,run_add]
  rfl

lemma Jump.relative (e : Jump M x y) : step M (rel x) = some (rel y) := by
  obtain ⟨w,r,hc,hh,ht⟩ := e
  simp only [cell] at hc
  simp only [step,rel,zero_add,hc,Option.map_some,hh]
  congr 2
  funext i
  rw [ht]
  rw [add_comm x.h, ← add_assoc]
  simp

lemma jump_exists {c : Config σ} (s : step M (rel x) = some c) :
    ∃ y, Jump M x y ∧ rel y = c := by
  generalize h : cell M x = v
  unfold cell at h
  cases v with
  | none => simp [step,rel,h] at s
  | some v =>
    obtain ⟨w,r,q⟩ := v
    let y : Point σ := ⟨q,x.h+(if r then 1 else -1),fun i => if i = x.h then w else x.t i⟩
    have e : Jump M x y := ⟨w,r,h,rfl,fun _ => rfl⟩
    exact ⟨y,e,Option.some.inj (e.relative.symm.trans s)⟩

lemma Path.relative {l : Log σ} (p : Path M x l y) :
    run M (rel x) l.length = some (rel y) := by
  induction p with
  | nil => rfl
  | more e _ ih => rw [List.length_cons,run_succ,e.relative]; exact ih

lemma extract {c : Config σ} {n : ℕ} (r : run M (rel x) n = some c) :
    ∃ l y, Path M x l y ∧ l.length = n ∧ rel y = c := by
  induction n generalizing x with
  | zero => exact ⟨[],x,.nil _,rfl,Option.some.inj r⟩
  | succ n ih =>
    rw [run_succ] at r
    cases h : step M (rel x) with
    | none => simp [h] at r
    | some c' =>
      obtain ⟨m,e,rfl⟩ := jump_exists h
      rw [h,Option.bind_some] at r
      obtain ⟨l,y,p,hl,hy⟩ := ih r
      exact ⟨_,y,.more e p,by simp [hl],hy⟩

def pair (s : σ) (p q : ℕ) : Config σ :=
  (s, fun i => decide ((0 ≤ i ∧ i ≤ (p : ℤ)) ∨ (p+2 ≤ i ∧ i ≤ (p : ℤ)+q+2)))

def out (s : σ) (n : ℕ) : Config σ :=
  (s, fun i => decide (i = -1 ∨ (1 ≤ i ∧ i ≤ (n : ℤ))))

def R (M : Machine σ) (x y : Config σ) : Prop := ∃ n, run M x n = some y

def Hit (M : Machine σ) (x y : Config σ) : Prop := ∃ n, 0 < n ∧ run M x n = some y

structure Rules (M : Machine σ) (s f : σ) : Prop where
  neq : s ≠ f
  update : ∀ p q : ℕ, 2 ≤ p → 2 ≤ q →
    (p.Prime ∧ q.Prime → Hit M (pair s p q) (pair s (p+q) 2)) ∧
    (¬ (p.Prime ∧ q.Prime) → Hit M (pair s p q) (pair s (p-1) (q+1)))
  unit : ∀ q : ℕ, 2 ≤ q → Hit M (pair s 1 q) (out f (q+1))
  halt : ∀ n, step M (out f n) = none

variable {s f : σ} {c c' c'' : Config σ}

lemma Hit.r (h : Hit M c c') : R M c c' := h.imp fun _ hh => hh.2

lemma R.trans (h : R M c c') (j : R M c' c'') : R M c c'' := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨k,hk⟩ := j
  exact ⟨i+k,by rw [run_add,hi]; exact hk⟩

lemma R.after {n i : ℕ} (ht : step M c'' = none) (h : run M c n = some c'')
    (j : run M c i = some c') : ∃ k, i+k=n ∧ run M c' k = some c'' := by
  by_cases lt : n < i
  · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le lt
    rw [hk, run_add] at j
    have z : run M c (n+1) = none := by
      change (run M c n).bind _ = _
      rw [h]; exact ht
    simp [z] at j
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt lt)
    rw [run_add,j] at h
    exact ⟨k,rfl,h⟩

lemma R.unique (h : R M c c') (g : R M c c'') (h₁ : step M c' = none)
    (h₂ : step M c'' = none) : c' = c'' := by
  obtain ⟨a,u⟩ := h
  obtain ⟨b,v⟩ := g
  obtain ⟨_,w,_⟩ := after h₁ u v
  obtain ⟨_,z,_⟩ := after h₂ v u
  have : a = b := by omega
  rw [← this] at v
  exact Option.some.inj (u.symm.trans v)

def absAt (c : Config σ) (h : ℤ) : Point σ := ⟨c.1,h,fun i => c.2 (i-h)⟩

@[simp] lemma rel_abs (c : Config σ) (h : ℤ) : rel (absAt c h) = c := by
  simp [rel,absAt]

@[simp] lemma abs_rel (x : Point σ) : absAt (rel x) x.h = x := by
  simp [rel,absAt]

end Sesame7Cuts

-- From Reach

/-! No fixed head displacement is assumed. A path returning too quickly
cannot distinguish longer inputs with the same two initial blocks up
to the last original one. -/
namespace Excursion
open Sesame7Cuts
set_option autoImplicit false
set_option maxHeartbeats 2200000
variable {σ : Type} {M : Machine σ} {s f : σ}
  {x y : Point σ} {l : Log σ} {p q : ℕ} {h : ℤ}

lemma span (a : Path M x l y) : x.h - y.h ≤ (l.length : ℤ) := by
  induction a with
  | nil => simp
  | more e _ ih =>
    have := e.adj
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
    omega

lemma untouched (a : Path M x l y) (i : ℤ)
    (short : (l.length : ℤ) < 2*i - x.h - y.h) :
    x.t i = y.t i ∧ word i l = [] := by
  induction a with
  | nil => exact ⟨rfl,rfl⟩
  | @more x z y l e b ih =>
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at short
    have adj := e.adj
    have back := span b
    have lt : x.h < i := by omega
    have lt' : z.h < i := by omega
    obtain ⟨same,no⟩ := ih (by omega)
    have neq : (ed x z).1 ≠ i := by
      simp only [ed]
      omega
    refine ⟨(e.same (ne_of_gt lt)).symm.trans same, ?_⟩
    simp [word_cons,neq,no]

def input (s : σ) (p q : ℕ) := absAt (pair s p q) 0
def decEnd (s : σ) (p q : ℕ) (h : ℤ) := absAt (pair s (p-1) (q+1)) h
abbrev Decr (M : Machine σ) (s : σ) (p q : ℕ) (h : ℤ) (l : Log σ) :=
  Path M (input s p q) l (decEnd s p q h)

lemma fast_center (hp : 2 ≤ p) (a : Decr M s p q h l)
    (fast : l.length < 2*(p+q)+5) : h = 0 := by
  by_contra bad
  let top : ℤ := max h 0 + p + q + 2
  have z := (untouched a top (by simp only [input,absAt,decEnd,top];omega)).1
  simp only [input,decEnd,absAt,pair,decide_eq_decide,top] at z
  omega

lemma decCost (hp : 2 ≤ p) (hq : 2 ≤ q) (a : Decr M s p q h l) :
    2*(p+1) ≤ l.length := by
  by_contra bl
  have eh := fast_center hp a (by omega)
  subst h
  have z := (untouched a (p+1) (by simp only [input,absAt,decEnd];omega)).1
  simp only [input,decEnd,absAt,pair,decide_eq_decide] at z
  omega

lemma downcost {t : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (r : run M (pair s p q) t = some (pair s (p-1) (q+1))) :
    2*(p+1) ≤ t := by
  obtain ⟨l,z,a,n,hz⟩ := extract (x:=input s p q) (by simpa only [input,rel_abs] using r)
  have b : Decr M s p q z.h l := by
    unfold Decr decEnd
    rw [← hz,abs_rel]
    exact a
  exact n ▸ decCost hp hq b

end Excursion

-- From LargePrime

/-! The head must travel out to the right on *every* decrement
with prime left input. The argument uses elementary long composite
intervals. No uniformity assumption on the transition table is made. -/
namespace Excursion
open Sesame7Cuts
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {σ : Type} {M : Machine σ} {s f : σ} {p q : ℕ}

lemma end_of_no_pair (g : Rules M s f) (hp : 1 ≤ p) (hq : 2 ≤ q)
    (bad : ∀ a b : ℕ, a ≤ p → a+b=p+q → ¬ (a.Prime ∧ b.Prime)) :
    R M (pair s p q) (out f (p+q)) := by
  induction p using Nat.strong_induction_on generalizing q with
  | ind p ih =>
    by_cases low : p=1
    · subst p
      rw [Nat.add_comm]
      exact (g.unit _ hq).r
    have hp2 : 2 ≤ p := by omega
    have d := ((g.update p q hp2 hq).2 (bad p q le_rfl rfl)).r
    have rest := ih (p-1) (by omega) (q:=q+1) (by omega) (by omega)
      (fun a b ha h => bad a b (by omega) (by omega))
    rw [show p-1+(q+1)=p+q by omega] at rest
    exact d.trans rest

end Excursion

-- From Chains

/-! A whole forced computation on an odd total. Intermediate pairs can be
visited out of order only at the cost of a repeat; the final halt ensures
uniqueness of the total running time. -/
namespace Excursion
open Sesame7Cuts Finset
set_option autoImplicit false
set_option maxHeartbeats 4000000
variable {σ : Type} {M : Machine σ} {s f : σ} {n p q : ℕ}

lemma unitCost (g : Rules M s f) (hq : 2 ≤ q) :
    ∃ n, 2 ≤ n ∧ run M (pair s 1 q) n = some (out f (q+1)) := by
  obtain ⟨i,h,r⟩ := g.unit q hq
  refine ⟨i,?_,r⟩
  by_contra h0
  have : i=1 := by omega
  subst i
  change step M (pair s 1 q) = _ at r
  simp [step,pair,out] at r
  rcases r with ((⟨_,e⟩|⟨_,e⟩)|(⟨_,e⟩|⟨_,e⟩))
  · have z := congrFun e (-1); norm_num at z
  · have z := congrFun e 0; norm_num at z
  · have z := congrFun e (-1); norm_num at z
  · have z := congrFun e 0; norm_num at z

lemma odd_helper {a b N : ℕ} (odd : N%2=1) (sum : a+b=N)
    (ha : a.Prime) (hb : b.Prime) : a = 2 ∨ b = 2 := by
  have := ha.eq_two_or_odd
  have := hb.eq_two_or_odd
  omega

end Excursion

-- From TwoKeys

/-! Communication across different executions. A first visit on the
far side of the separator determines TWO integers, the absolute cut
and (at least) the number of primes in the left range. Both distinctions
are forced by legal continuations of the same prefix. -/
namespace Fresh
open Sesame7Cuts Excursion
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {σ : Type} {M : Machine σ} {s f : σ} {p q a b K c : ℕ} {y z : Point σ}

lemma winner (g : Rules M s f) (h : c.Prime) (hc : c ≤ p)
    (hq : 2 ≤ q) (hr : (p+q-c).Prime) :
    R M (pair s p q) (pair s (p+q) 2) := by
  induction p using Nat.strong_induction_on generalizing q with
  | ind p ih =>
    have p2 := h.two_le.trans hc
    have step := g.update p q p2 hq
    by_cases b : p.Prime ∧ q.Prime
    · exact (step.1 b).r
    have lt : c < p := by
      by_contra! no
      have he := le_antisymm no hc
      subst p
      rw [show c+q-c=q by omega] at hr
      exact b ⟨h,hr⟩
    have eq : p-1+(q+1)=p+q := by omega
    have hit := ih (p-1) (by omega) (by omega) (q:=q+1) (by omega) (by rw [eq];exact hr)
    rw [eq] at hit
    exact (step.2 b).r.trans hit

end Fresh

-- From Double

/-! Crossing obstruction for *both* input blocks of a growing update
on an odd total. No primality assumption on either input. The right block
works for all totals. Inspired by Sesame7's splice, with different
arithmetic (one even factorial suffices for all possible remaining pairs). -/
namespace DoubleCuts
open Sesame7Cuts Excursion
set_option autoImplicit false
set_option maxHeartbeats 4000000
variable {σ : Type} {M : Machine σ} {s f : σ} {p q d : ℕ}
         {h a : ℤ} {l : Log σ} {side : Bool}

def initial (s : σ) (p q : ℕ) (side : Bool) (n : ℕ) :=
  if side then input s (p+n) q else input s p (q+n)
def band (p q : ℕ) (side : Bool) (a : ℤ) (d : ℕ) : Prop :=
  if side then 1 ≤ a ∧ a+d ≤ (p:ℤ)+1
  else (p:ℤ)+2 ≤ a ∧ a+d ≤ (p:ℤ)+q+3

lemma initial_join (bound : band p q side a d) (s : σ) (n : ℕ) :
    join (a+d) (input s p q) (tr d (initial s p q side n)) =
      initial s p q side (d+n) := by
  have lt : (0:ℤ) < a+d := by unfold band at bound; split at bound <;> omega
  cases side <;> simp only [band,Bool.false_eq_true,↓reduceIte] at bound <;>
    simp only [initial,join,input,absAt,tr,lt,Bool.false_eq_true,↓reduceIte] <;>
    congr 1 <;> funext i <;> unfold joinT <;> split <;>
    simp only [pair,decide_eq_decide] <;> omega

end DoubleCuts

-- From SpliceCost

/- Sesame7, discussion #9250 comment 20678728, Apache-2.0.
Modified below: splice carries an explicit length bound, used for
arbitrary left-block stretches. -/
namespace DoubleCuts
open Sesame7Cuts Excursion
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {σ : Type} {M : Machine σ} {a b : ℤ} {x y u v : Point σ}

theorem spliceCost {l r : Log σ} (h : a < b) (p : Path M x l y) (q : Path M u r v)
    (s : synced b x u) (c : word b l = word b r) :
    synced b y v ∧ ∃ t, Path M (join b x u) t (join b y v) ∧ word a t = word a l ∧ t.length ≤ l.length+r.length := by
  suffices ∀ N : ℕ, l.length + r.length ≤ N →
      synced b y v ∧ ∃ t, Path M (join b x u) t (join b y v) ∧ word a t = word a l ∧ t.length ≤ l.length+r.length from
    this _ le_rfl
  intro N
  induction N using Nat.strong_induction_on generalizing x u l r with
  | ind N ih =>
    intro bound
    rcases p.peel b with ⟨m,L,rfl,e,f,d⟩ | stopL
    · have cc : word b L = word b r := by simpa [word_cons,d] using c
      have sm := e.away d
      have sy : synced b m u := sm.symm.trans s
      obtain ⟨hv,t,g,w,small⟩ := ih (L.length+r.length) (by simp at bound; omega) f q sy cc le_rfl
      refine ⟨hv,?_⟩
      by_cases hx : x.h < b
      · obtain ⟨hs,hh⟩ := e.left b u hx (sm.mp hx)
        refine ⟨_, .more hs g,?_,by simp;omega⟩
        simp only [hh,word_cons,w]
      · have hm := mt sm.mpr hx
        have he : join b x u = join b m u := by
          simp only [join,ite_eq_right hx,ite_eq_right hm]
          congr 1
          funext i
          by_cases hi : i < b
          · simp [joinT,hi,e.same (show i ≠ x.h by omega)]
          · simp [joinT,hi]
        have hn : (ed x m).1 ≠ a := by change max x.h m.h ≠ a; omega
        exact ⟨t,he.symm ▸ g,by simpa [word_cons,hn] using w,by simp;omega⟩
    rcases q.peel b with ⟨m,R,rfl,e,f,d⟩ | stopR
    · have cc : word b l = word b R := by simpa [word_cons,d] using c
      have sm := e.away d
      have sy : synced b x m := s.trans sm
      obtain ⟨hv,t,g,w,small⟩ := ih (l.length+R.length) (by simp at bound; omega) p f sy cc le_rfl
      refine ⟨hv,?_⟩
      by_cases hu : u.h < b
      · have hx := s.mpr hu
        have he : join b x u = join b x m := by
          simp only [join,ite_eq_left hx]
          congr 1
          funext i
          by_cases hi : i < b
          · simp [joinT,hi]
          · simp [joinT,hi,e.same (show i ≠ u.h by omega)]
        exact ⟨t,he.symm ▸ g,w,by simp;omega⟩
      · obtain ⟨hs,hh⟩ := e.right x (mt s.mp hu) hu (mt sm.mpr hu) h
        exact ⟨_, .more hs g,by simpa [word_cons,hh] using w,by simp;omega⟩
    rcases stopL with ⟨rfl,rfl⟩ | ⟨m,L,rfl,e,f,d⟩ <;>
      rcases stopR with ⟨rfl,rfl⟩ | ⟨n,R,rfl,i,j,k⟩
    · exact ⟨s, [], .nil _, rfl,le_refl _⟩
    · simp [word_cons,k] at c
    · simp [word_cons,d] at c
    · simp only [word_cons,d,k,↓reduceIte,List.cons.injEq] at c
      obtain ⟨sm,hs,hh⟩ := e.meet i s d k c.1
      obtain ⟨hv,t,g,w,small⟩ := ih (L.length+R.length) (by simp at bound; omega) f j sm c.2 le_rfl
      exact ⟨hv,_, .more hs g,by simp [word_cons,hh,d,ne_of_gt h,w],by simp;omega⟩

end DoubleCuts

-- From Terminal
/-! A terminal run is expensive even if its final configuration is not
specified. This makes output-zone and endpoint alignment restrictions
unnecessary when pumping crossing words in complete computations. -/
namespace TerminalRank
open Sesame7Cuts Excursion DoubleCuts
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {σ : Type} {M : Machine σ} {s f : σ} {p q d n : ℕ}
         {a b : ℤ} {x y z : Point σ} {c : Config σ} {l : Log σ} {side : Bool}

theorem quadratic (g : Rules M s f) (hp : 1 ≤ p) (hq : 2 ≤ q)
    (runEnd : run M (pair s p q) n = some c) (last : step M c = none) :
    (p+1)*(p+2) ≤ n+4 := by
  induction n using Nat.strong_induction_on generalizing p q with
  | ind n ih =>
    by_cases small : p=1
    · subst p
      obtain ⟨t,ht,w⟩ := unitCost g hq
      obtain ⟨j,eq,_⟩ := R.after last runEnd w
      omega
    have hp' : 2 ≤ p := by omega
    have e := g.update _ _ hp' hq
    by_cases win : p.Prime ∧ q.Prime
    · obtain ⟨t,u,w⟩ := e.1 win
      obtain ⟨j,eq,rest⟩ := R.after last runEnd w
      have cost := ih j (by omega) (show 1 ≤ p+q by omega) le_rfl rest
      exact (Nat.mul_le_mul (by omega : p+1 ≤ p+q+1)
        (by omega : p+2 ≤ p+q+2)).trans (cost.trans (by omega))
    · obtain ⟨t,u,w⟩ := e.2 win
      obtain ⟨j,eq,rest⟩ := R.after last runEnd w
      have cost := ih j (by omega) (show 1 ≤ p-1 by omega) (show 2 ≤ q+1 by omega) rest
      have v := downcost hp' hq w
      rw [show p-1+1=p by omega,show p-1+2=p+1 by omega] at cost
      rw [show (p+1)*(p+2) = p*(p+1)+2*(p+1) by ring]
      omega

lemma preserve (same : synced b y z)
    (t : step M (rel y) = none) (u : step M (rel z) = none) :
    step M (rel (join b y z)) = none := by
  by_cases h : y.h < b
  · simpa [join,h,rel,step,joinT] using t
  · have e := mt same.mpr h
    simpa [join,h,e,rel,step,joinT] using u

lemma trRel (d : ℤ) (y : Point σ) : rel (tr d y) = rel y := by
  simp only [rel,tr]
  congr 1
  funext i
  rw [show i+(y.h+d)-d = i+y.h by omega]

/-- The two halves of a spliced, halted configuration do not have to agree
on an output shape. The active cell is on just one side, so it still halts. -/
theorem stretch (bound : band p q side a d) (dd : 0 < d)
    (path : Path M (input s p q) l y)
    (halt : step M (rel y) = none) (w : word a l = word (a+d) l) :
    ∀ i : ℕ, ∃ L z, Path M (initial s p q side (d*i)) L z ∧
      step M (rel z) = none ∧ word a L = word a l ∧ L.length ≤ l.length*(i+1) := by
  intro i
  induction i with
  | zero => exact ⟨l,y,by simpa [initial] using path,halt,rfl,by simp⟩
  | succ i ih =>
    obtain ⟨L,z,H,last,W,small⟩ := ih
    have same : synced (a+d) (input s p q) (tr d (initial s p q side (d*i))) := by
      cases side <;> simp only [band,Bool.false_eq_true,↓reduceIte] at bound <;>
        simp only [synced,tr,initial,input,absAt,Bool.false_eq_true,↓reduceIte] <;> omega
    have eq : word (a+d) l = word (a+d) (shift d L) := by rw [shift_word,W,w]
    obtain ⟨sync,t,F,T,lt⟩ := spliceCost (a:=a) (by omega) path (H.translate d) same eq
    rw [initial_join bound] at F
    rw [Nat.mul_succ, Nat.add_comm (d*i)]
    refine ⟨t,_,F,preserve sync halt (by rw [trRel]; exact last),T,?_⟩
    simp only [shift,List.length_map] at lt
    rw [Nat.mul_succ l.length (i+1)]
    omega

/-- Distinct full transcripts on the whole left block, without assuming
anything about output position, initial state count, or the primes. -/
theorem left (g : Rules M s f) (hp : 1 ≤ p) (hq : 2 ≤ q)
    (path : Path M (input s p q) l y) (halt : step M (rel y) = none)
    (lo : 1 ≤ a) (gap : a < b) (hi : b ≤ (p:ℤ)+1) : word a l ≠ word b l := by
  let d := (b-a).toNat
  have dd : 0 < d := by unfold d;omega
  have eb : b=a+d := by unfold d;omega
  have bd : band p q true a d := by simp [band,lo];omega
  rw [eb]
  intro e
  let i := l.length+1
  obtain ⟨L,z,H,last,_,small⟩ := stretch bd dd path halt e i
  have h := H.relative
  simp only [initial,↓reduceIte,input,rel_abs] at h
  have large := quadratic g (show 1 ≤ p+d*i by omega) hq h last
  have di : i ≤ d*i := by simpa using Nat.mul_le_mul_right i dd
  have m := Nat.mul_le_mul (by omega : i+2 ≤ p+d*i+1) (by omega : i+3 ≤ p+d*i+2)
  have big := m.trans large
  change (l.length+1+2)*(l.length+1+3) ≤ _ at big
  rw [show (l.length+1+2)*(l.length+1+3) =
    l.length*(l.length+1+1)+5*l.length+12 by ring] at big
  unfold i at small
  omega

#print axioms quadratic
#print axioms left
end TerminalRank

-- From Channel
namespace Channel
open Sesame7Cuts
variable {σ : Type} {M : Machine σ} {x y z : Point σ}
lemma deterministic (U : Jump M x y) (V : Jump M x z) : y=z := by
  obtain ⟨i,j,c,h,t⟩ := U
  obtain ⟨i',j',c',h',t'⟩ := V
  obtain ⟨rfl,b⟩ := Prod.mk.inj (Option.some.inj (c.symm.trans c'))
  obtain ⟨rfl,b⟩ := Prod.mk.inj b
  have th : y.t = z.t := funext fun i => (t i).trans (t' i).symm
  have hh := h.trans h'.symm
  cases y; cases z; simp_all

end Channel

-- From HalfLeg
/-!
The active side of a cut is either the left half (true) or the right
half (false). A call returns on crossing out, or on a genuine halt inside.
There is no time limit, no bound on the size of either half, and no
requirement that the final head be at a particular absolute coordinate.
-/
namespace HalfMemory
open Sesame7Cuts Excursion Finset
set_option autoImplicit false
set_option maxHeartbeats 3800000
variable {σ : Type} {M : Machine σ} {s f : σ}
    {x y z u v : Point σ} {l t : Log σ} {a : ℤ} {b : Bool}
    {m n k : ℕ} {r P : ℕ}

def On (a : ℤ) (b : Bool) (i : ℤ) := (i<a ↔ b=true)
instance (a : ℤ) (b : Bool) (i : ℤ) : Decidable (On a b i) := by unfold On;infer_instance
def paste (a : ℤ) (b : Bool) (T W : Tape) : Tape := fun i => if On a b i then T i else W i
def mask (a : ℤ) (b : Bool) (T : Tape) : Tape := paste a b T (fun _ => false)
def spliceAt (a : ℤ) (b : Bool) (x : Point σ) (W : Tape) : Point σ :=
  ⟨x.q,x.h,paste a b x.t W⟩

lemma mask_eq {T W : Tape} :
    mask a b T = mask a b W ↔ ∀ i, On a b i → T i = W i := by
  constructor
  · intro h i k
    simpa [mask,paste,k] using congrFun h i
  · intro h
    funext i
    by_cases g : On a b i
    · simp [mask,paste,g,h i g]
    simp [mask,paste,g]

lemma flip (a : ℤ) (b : Bool) (i : ℤ) : On a (!b) i ↔ ¬On a b i := by
  cases b <;> simp [On]

lemma assembled {T W V : Tape} (E : mask a b V=mask a b T)
    (F : mask a (!b) V=mask a (!b) W) : V = paste a b T W := by
  funext i
  unfold paste
  split
  · exact mask_eq.mp E _ (by assumption)
  · exact mask_eq.mp F _ ((flip _ _ _).mpr (by assumption))

lemma noStep : step M (rel x) = none ↔ cell M x = none := by
  simp [step,rel,cell]

lemma done (e : Jump M x y) : cell M x ≠ none := by
  obtain ⟨_,_,eq,_⟩ := e
  rw [eq];simp

lemma cutJump (e : Jump M x y) (g : On a b x.h) (W : Tape) :
    Jump M (spliceAt a b x W) (spliceAt a b y W) := by
  obtain ⟨w,d,E,H,R⟩ := e
  refine ⟨w,d,?_,H,?_⟩
  · simpa [spliceAt,paste,g,cell] using E
  intro i
  by_cases h : i=x.h
  · subst i;simp [spliceAt,paste,R,g]
  simp [spliceAt,paste,R,h]

def over (M : Machine σ) (a : ℤ) (b : Bool) (x : Point σ) :=
  ¬ On a b x.h ∨ cell M x=none

inductive Leg (M : Machine σ) (a : ℤ) (b : Bool) : Point σ → Point σ → Prop where
  | endAt {x : Point σ} : over M a b x → Leg M a b x x
  | go {x y z : Point σ} : On a b x.h → Jump M x y → Leg M a b y z → Leg M a b x z

lemma Leg.single (A : Leg M a b x y) (B : Leg M a b x z) : y=z := by
  induction A generalizing z with
  | endAt e =>
    cases B with
    | endAt => rfl
    | go h j _ => exact (e.elim (fun n => n h) (done j)).elim
  | go h j _ ih =>
    cases B with
    | endAt e => exact (e.elim (fun n => n h) (done j)).elim
    | go _ k D => cases Channel.deterministic j k;exact ih D

lemma Leg.copy (A : Leg M a b x y) (W : Tape) :
    Leg M a b (spliceAt a b x W) (spliceAt a b y W) := by
  induction A with
  | @endAt x e =>
    apply Leg.endAt
    by_cases h : On a b x.h
    · right
      simpa [cell,spliceAt,paste,h] using e.resolve_left (not_not.mpr h)
    · exact .inl h
  | go h j _ ih => exact .go h (cutJump j h W) ih

lemma cat (A : Path M x l y) (B : Path M y t z) : Path M x (l++t) z := by
  induction A with
  | nil => exact B
  | more h _ ih => exact .more h (ih B)

lemma Leg.path (A : Leg M a b x y) : ∃ w, Path M x w y := by
  induction A with
  | endAt => exact ⟨[],.nil _⟩
  | go _ h _ ih => obtain ⟨w,E⟩ := ih;exact ⟨_,.more h E⟩

lemma Leg.final (A : Leg M a b x y) : over M a b y := by
  induction A with
  | endAt e => exact e
  | go _ _ _ ih => exact ih

lemma fixed (e : Jump M x y) (h : On a b x.h) :
    mask a (!b) y.t=mask a (!b) x.t := by
  apply mask_eq.mpr
  intro i hi
  exact e.same (fun k => (flip _ _ _).mp hi (k.symm ▸ h))

lemma Leg.other (A : Leg M a b x y) :
    mask a (!b) y.t=mask a (!b) x.t := by
  induction A with
  | endAt => rfl
  | go h e _ ih => exact ih.trans (fixed e h)

lemma Leg.split (A : Path M x l y) (last : cell M y=none) :
    ∃ u t, Leg M a b x u ∧ Path M u t y ∧
      t.length ≤ l.length ∧ (On a b u.h → u=y) ∧
      (On a b x.h → (¬On a b u.h) → t.length < l.length) := by
  induction A with
  | nil => exact ⟨_,[],.endAt (.inr last),.nil _,le_rfl,fun _ => rfl,fun h n => (n h).elim⟩
  | @more x z y l E A ih =>
    by_cases h : On a b x.h
    · obtain ⟨u,t,C,F,k,w,_⟩ := ih last
      exact ⟨u,t,.go h E C,F,by simp;omega,w,by simp;omega⟩
    · exact ⟨x,_,.endAt (.inl h),.more E A,le_rfl,fun g => (h g).elim,fun g => (h g).elim⟩

#print axioms Leg.copy
#print axioms Leg.split
end HalfMemory

-- From HalfBook
/-!
An address in a shelf denotes a complete snapshot of a half-tape at a
handover. A query is an entering control state or the initial request.
A reply is a returning control state or an internal halt. An unanswered
query is allowed. Only the observed calls are needed in the theorem.
-/
namespace HalfMemory
open Sesame7Cuts Excursion Finset
set_option autoImplicit false
set_option maxHeartbeats 3800000
variable {σ : Type} {M : Machine σ} {s f : σ}
    {x y z u v : Point σ} {l t : Log σ} {a : ℤ} {b : Bool}
    {m n k : ℕ} {r P : ℕ}

abbrev Shelf (m : ℕ) := Fin m → Tape
abbrev Port (m : ℕ) (σ : Type) := Fin m × Option σ
abbrev Program (m : ℕ) (σ : Type) := Port m σ → Option (Port m σ)
def gate (a : ℤ) (b : Bool) := if b then a-1 else a

def atPort (a : ℤ) (b : Bool) (s : σ) (q : Option σ) (x : Point σ) :=
  match q with
  | none => x.h=0 ∧ x.q=s
  | some v => x.h=gate a b ∧ x.q=v

def call (a : ℤ) (b : Bool) (s : σ) (q : Option σ) (W : Tape) : Point σ :=
  match q with
  | none => ⟨s,0,W⟩
  | some v => ⟨v,gate a b,W⟩

def reply (a : ℤ) (b : Bool) (x : Point σ) :=
  if On a b x.h then (none : Option σ) else some x.q

lemma crossing (j : Jump M x y) (u : ¬ On a b x.h) (v : On a b y.h) :
    y.h=gate a b := by
  have := j.adj
  cases b <;> simp [gate,On] at * <;> omega

lemma exitHead (L : Leg M a b x y) (u : On a b x.h) (v : ¬On a b y.h) :
    y.h=gate a (!b) := by
  induction L with
  | endAt => contradiction
  | @go x z y h J Q ih =>
    by_cases e : On a b z.h
    · exact ih e v
    have eq := crossing (a:=a) (b:=!b) J (by rwa [flip,not_not]) ((flip _ _ _).mpr e)
    cases Q with
    | endAt => exact eq
    | go n _ _ => exact (e n).elim

end HalfMemory

-- From RayLeg
/- An actual run, viewed as calls to two deterministic machines on half-tapes.
No clocks are shared; the only messages are the states at the crossing steps. -/
namespace CrossRay
open Sesame7Cuts Excursion HalfMemory Finset
set_option autoImplicit false
set_option maxHeartbeats 3800000
variable {σ : Type} {M : Machine σ} {s f : σ} {x y z u : Point σ}
   {a b : Bool} {l t : Log σ} {r g : ℕ → σ} {m n i j : ℕ}

def room (b : Bool) (x : Point σ) : Point σ := ⟨x.q,x.h,mask 0 b x.t⟩

open Classical in
noncomputable def answer (M : Machine σ) (b : Bool) (x : Point σ) : Point σ :=
  if h : ∃ y, Leg M 0 b x y then h.choose else x

lemma correct (W : Leg M 0 b x y) : answer M b (room b x)=room b y := by
  have J : Leg M 0 b (room b x) (room b y) := W.copy (fun _ => false)
  have e : ∃ v, Leg M 0 b (room b x) v := ⟨_,J⟩
  rw [answer,dite_eq_left e]
  exact Leg.single e.choose_spec J

lemma first (P : Path M x l y) (last : cell M y=none) (st : On 0 b x.h) :
    (word 0 l=[] ∧ Leg M 0 b x y ∧ On 0 b y.h) ∨
    ∃ z t, word 0 l = z.q :: word 0 t ∧ Leg M 0 b x z ∧
      Path M z t y ∧ ¬ On 0 b z.h := by
  induction P with
  | nil => exact .inl ⟨rfl,.endAt (.inr last),st⟩
  | @more x v y t J P ih =>
    rw [word_cons]
    have adj := J.adj
    by_cases next : On 0 b v.h
    · have notcross : (ed x v).1 ≠ 0 := by
        cases b <;> simp [On,ed] at st next ⊢ <;>omega
      rw [ite_eq_right notcross]
      rcases ih last next with ⟨e,leg,H⟩|⟨z,w,eq,leg,Q,H⟩
      · exact .inl ⟨e,.go st J leg,H⟩
      exact .inr ⟨z,w,eq,.go st J leg,Q,H⟩
    have yes : (ed x v).1=0 := by
      cases b <;> simp [On,ed] at st next ⊢ <;>omega
    exact .inr ⟨v,t,by rw [ite_eq_left yes];rfl,.go st J (.endAt (.inl next)),P,next⟩

def turn (i : ℕ) := decide (i%2=0)

@[simp] lemma turn_succ (i : ℕ) : turn (i+1) = !(turn i) := by
  apply Bool.eq_iff_iff.mpr
  simp [turn]
  omega

noncomputable def shiftSide (M : Machine σ) (b : Bool) (p : Point σ)
    (active : Bool) (sent : σ) : Point σ :=
  if b=active then answer M b p else ⟨sent,gate 0 b,p.t⟩

noncomputable def phase (M : Machine σ) (b : Bool) (x : Point σ) (r : ℕ → σ) :
    ℕ → Point σ
  | 0 => x
  | i+1 => shiftSide M b (phase M b x r i) (turn i) (r i)

noncomputable def query (M : Machine σ) (b : Bool) (x : Point σ) (r : ℕ → σ)
    (i : ℕ) := answer M b (phase M b x r i)

noncomputable def signal (M : Machine σ) (b : Bool) (x : Point σ) (r : ℕ → σ)
    (i : ℕ) := reply 0 b (query M b x r i)

lemma phase_eq (G : ∀ t < i, r t=g t) : phase M b x r i = phase M b x g i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [phase,phase,ih (fun _ u => G _ (by omega)),G i (by omega)]

lemma signal_eq (G : ∀ t < i, r t=g t) : signal M b x r i = signal M b x g i := by
  simp only [signal,query,phase_eq G]
#print axioms first
end CrossRay

namespace DownRank
open Sesame7Cuts Excursion DoubleCuts Finset
set_option autoImplicit false
set_option maxHeartbeats 4500000
variable {σ : Type} {M : Machine σ} {s f : σ} {p q d i n : ℕ}
         {a b h : ℤ} {l : Log σ}

theorem gapAP (p : ℕ) (hd : 0 < d) (co : q.Coprime d) :
    ∃ i : ℕ, (q+d*i).Prime ∧
      ∀ u, q+d*i < u → u ≤ q+d*i+p → ¬u.Prime := by
  obtain ⟨A,lt,pa,eq⟩ := Nat.forall_exists_prime_gt_and_modEq (p+q+d) hd.ne' co
  let L := d * ∏ t ∈ range p, (A+(t+1))
  have dp : d ∣ L := dvd_mul_right _ _
  have hl : 0 < L := Nat.mul_pos hd (prod_pos fun t _ => by omega)
  have al : A.Coprime L := by
    apply Nat.Coprime.mul_right
    · exact pa.coprime_iff_not_dvd.mpr (fun h => (by have := Nat.le_of_dvd hd h;omega))
    refine Nat.coprime_prod_right_iff.mpr (fun t ht => ?_)
    apply pa.coprime_iff_not_dvd.mpr
    have := mem_range.mp ht
    intro bad
    have := Nat.le_of_dvd (by omega : 0<t+1) ((Nat.dvd_add_right (dvd_refl A)).mp bad)
    omega
  obtain ⟨P,big,pr,cong⟩ := Nat.forall_exists_prime_gt_and_modEq A hl.ne' al
  have e := (Nat.ModEq.of_dvd dp cong).trans eq
  obtain ⟨i,v⟩ := e.symm.dvd'
  rw [show P=q+d*i by omega] at pr cong big
  refine ⟨i,pr,fun u lo hi => ?_⟩
  let t := u-(q+d*i)-1
  have ht : t ∈ range p := mem_range.mpr (by unfold t;omega)
  have dl : A+(t+1) ∣ L := dvd_mul_of_dvd_right
    (dvd_prod_of_mem (fun v => A+(v+1)) ht) d
  have ucong := (Nat.ModEq.of_dvd dl cong).add_right (t+1)
  have du := Nat.modEq_zero_iff_dvd.mp (ucong.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
  rw [show q+d*i+(t+1)=u by unfold t;omega] at du
  exact Nat.not_prime_of_dvd_of_lt du (by omega) (by unfold t;omega)


end DownRank

-- BEGIN RayStage
namespace CrossRay
open Sesame7Cuts Excursion HalfMemory Finset
set_option autoImplicit false
set_option maxHeartbeats 3800000
variable {σ : Type} {M : Machine σ} {s f : σ} {x y z u : Point σ}
   {a b : Bool} {l t : Log σ} {r g : ℕ → σ} {m n i j : ℕ}

variable {U : Bool → Point σ} {w : List σ}

def matchesRay (w : List σ) (r : ℕ → σ) := ∀ i (h : i < w.length), w[i] = r i

def begins (U : Bool → Point σ) (x : Point σ) :=
  On 0 true x.h ∧ U true = room true x ∧ (U false).t = mask 0 false x.t

def ready (M : Machine σ) (U : Bool → Point σ) (r : ℕ → σ) (i : ℕ) (z : Point σ) :=
  On 0 (turn i) z.h ∧
  phase M (turn i) (U (turn i)) r i=room (turn i) z ∧
  (phase M (!(turn i)) (U (!(turn i))) r i).t=mask 0 (!(turn i)) z.t

lemma ready.next (A : ready M U r i x) (Q : Leg M 0 (turn i) x z)
    (cross : ¬ On 0 (turn i) z.h) (head : z.q=r i) : ready M U r (i+1) z := by
  obtain ⟨h,J,D⟩ := A
  unfold ready
  rw [turn_succ,Bool.not_not,phase,phase]
  refine ⟨(HalfMemory.flip _ _ _).mpr cross,?_,?_⟩
  · have e := exitHead Q h cross
    have ne : (!(turn i)) ≠ turn i := by cases turn i <;> decide
    rw [shiftSide,ite_eq_right ne,D,←Q.other,←head,←e]
    rfl
  rw [shiftSide,ite_eq_left rfl,J,correct Q]
  rfl

def resume (M : Machine σ) (U : Bool → Point σ) (r : ℕ → σ)
    (i : ℕ) (w : List σ) (y : Point σ) :=
  ∃ x l, ready M U r i x ∧ Path M x l y ∧ word 0 l=w.drop i

lemma resume.more (A : resume M U r i w y) (last : cell M y=none)
    (matchW : matchesRay w r) (lt : i < w.length) :
    signal M (turn i) (U (turn i)) r i = some (r i) ∧ resume M U r (i+1) w y := by
  obtain ⟨x,l,H,P,W⟩ := A
  rw [List.drop_eq_getElem_cons lt,matchW i lt] at W
  rcases first P last H.1 with ⟨e,_⟩|⟨z,t,eq,J,D,cross⟩
  · rw [e] at W;contradiction
  obtain ⟨e,h⟩ := List.cons.inj (eq.symm.trans W)
  refine ⟨?_,z,t,H.next J cross e,D,h⟩
  rw [signal,query,H.2.1,correct J]
  change (if On 0 (turn i) z.h then none else some z.q) = _
  rw [ite_eq_right cross,e]

lemma resume.endAt (A : resume M U r w.length w y) (last : cell M y=none) :
    let b := turn w.length
    signal M b (U b) r w.length=none ∧ query M b (U b) r w.length = room b y ∧
    (phase M (!b) (U (!b)) r w.length).t=mask 0 (!b) y.t ∧ On 0 b y.h := by
  obtain ⟨x,l,H,P,W⟩ := A
  rw [List.drop_eq_nil_iff.mpr le_rfl] at W
  rcases first P last H.1 with ⟨_,J,h⟩|⟨z,t,eq,_⟩
  · have eq : query M (turn w.length) (U (turn w.length)) r w.length =
        room (turn w.length) y := by rw [query,H.2.1,correct J]
    refine ⟨?_,eq,H.2.2.trans J.other.symm,h⟩
    simp only [signal,eq,reply,room,h,↓reduceIte]
  rw [W] at eq;contradiction

structure Complete (M : Machine σ) (U : Bool → Point σ) (r : ℕ → σ)
    (n : ℕ) (y : Point σ) : Prop where
  past (i : ℕ) : i < n → signal M (turn i) (U (turn i)) r i=some (r i)
  stop : signal M (turn n) (U (turn n)) r n=none
  active : query M (turn n) (U (turn n)) r n=room (turn n) y
  passive : (phase M (!(turn n)) (U (!(turn n))) r n).t=mask 0 (!(turn n)) y.t
  inside : On 0 (turn n) y.h

theorem complete (H : begins U x) (P : Path M x l y) (last : cell M y=none)
    (G : matchesRay (word 0 l) r) : Complete M U r (word 0 l).length y := by
  have all (i) (le : i ≤ (word 0 l).length) : resume M U r i (word 0 l) y := by
    induction i with
    | zero => exact ⟨_,_,H,P,rfl⟩
    | succ i ih => exact ((ih (by omega)).more last G le).2
  obtain ⟨a,b,c,e⟩ := (all _ le_rfl).endAt last
  exact ⟨fun i hi => ((all i hi.le).more last G hi).1,a,b,c,e⟩
#print axioms complete
end CrossRay

-- BEGIN RayGrid
/- Only odd totals. The unique possible prime pair contains 2.
A single further increase already gives a multiple of 3 instead. -/
namespace CrossRay
open Sesame7Cuts Excursion HalfMemory Finset
set_option autoImplicit false
set_option maxHeartbeats 3800000
variable {σ : Type} {M : Machine σ} {s f : σ} {x y z u : Point σ}
   {a b : Bool} {l t : Log σ} {r g : ℕ → σ} {m n i j : ℕ}

def size (n : ℕ) := 6*n+6
def wall (i : ℕ) := 6*i+4
def bonus (n : ℕ) := if (6*n+7).Prime then 2 else 0
def total (n : ℕ) := 6*n+9+bonus n

lemma smallBonus (n : ℕ) : bonus n=0 ∨ bonus n=2 := by
  unfold bonus
  split <;> simp

lemma total_inj (h : total i=total j) : i=j := by
  have := smallBonus i
  have := smallBonus j
  unfold total at h
  omega

lemma different (lt : i < j) : ∃ t, bonus (t+i) ≠ bonus (t+j) := by
  obtain ⟨t,prime,h⟩ := DownRank.gapAP (q:=6*i+7) (d:=6) (6*j+12) (by decide)
    (by rw [Nat.coprime_comm,Nat.coprime_iff_gcd_eq_one,Nat.gcd_rec,show (6*i+7)%6=1 by omega]; decide)
  have good : (6*(t+i)+7).Prime := by rwa [show 6*(t+i)+7=6*i+7+6*t by omega]
  have bad := h (6*(t+j)+7) (by omega) (by omega)
  exact ⟨t,by simp [bonus,good,bad]⟩

lemma distinct_cols (h : ∀ t, bonus (t+i)=bonus (t+j)) : i=j := by
  rcases lt_trichotomy i j with e|e|e
  · obtain ⟨t,H⟩ := different e
    exact (H (h t)).elim
  · exact e
  obtain ⟨t,H⟩ := different e
  exact (H (h t).symm).elim

lemma noPair {p q : ℕ} (G : Rules M s f) (hp : 1≤p) (hq : 2≤q)
    (odd : (p+q)%2=1) (co : ¬ (p+q-2).Prime) :
    R M (pair s p q) (out f (p+q)) := by
  apply end_of_no_pair G hp hq
  intro a b le eq pr
  rcases odd_helper odd eq pr.1 pr.2 with ha|hb
  · exact co (by rw [show p+q-2=b by omega];exact pr.2)
  exact co (by rw [show p+q-2=a by omega];exact pr.1)

lemma ends (G : Rules M s f) (n : ℕ) :
    R M (pair s (size n) 3) (out f (total n)) := by
  unfold total size bonus
  split
  · rename_i p
    have first := Fresh.winner (q:=3) (p:=6*n+6) G Nat.prime_two (by omega)
      (by decide) (by simpa only [show 6*n+6+3-2=6*n+7 by omega] using p)
    refine first.trans (noPair G (by omega) le_rfl (by omega) ?_)
    exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero (by omega :
      (6*n+6+3+2-2)%3=0)) (by decide) (by omega)
  · rename_i p
    exact noPair G (by omega) (by decide) (by omega) (by rwa [show 6*n+6+3-2=6*n+7 by omega])

structure Movie (M : Machine σ) (s f : σ) (n : ℕ) where
  log : Log σ
  endPt : Point σ
  route : Path M (input s (size n) 3) log endPt
  result : rel endPt=out f (total n)
  halt : cell M endPt=none

theorem movies (G : Rules M s f) (n : ℕ) : Nonempty (Movie M s f n) := by
  obtain ⟨t,q⟩ := ends G n
  obtain ⟨l,y,P,_,E⟩ := extract (x:=input s (size n) 3) (by simpa [input] using q)
  exact ⟨l,y,P,E,noStep.mp (by rw [E]; exact G.halt _)⟩

abbrev Cinema (M : Machine σ) (s f : σ) := ∀ n, Movie M s f n

def transcript (F : Cinema M s f) (i j : ℕ) : List σ :=
  word (wall i) (F (i+j)).log

def finish (F : Cinema M s f) (i j : ℕ) := tr (-(wall i:ℤ)) (F (i+j)).endPt

lemma noRepeat (G : Rules M s f) (F : Cinema M s f) {u v : ℕ} (lt : i < u)
    (eq : i+j=u+v) : transcript F i j ≠ transcript F u v := by
  unfold transcript
  rw [←eq]
  exact TerminalRank.left G (by unfold size;omega) (by decide) (F (i+j)).route
    (noStep.mpr (F (i+j)).halt) (by unfold wall;omega)
      (by unfold wall;omega) (by unfold size wall;omega)

#print axioms ends
#print axioms distinct_cols
#print axioms noRepeat
end CrossRay

-- BEGIN RayWall
namespace CrossRay
open Sesame7Cuts Excursion HalfMemory Finset
set_option autoImplicit false
set_option maxHeartbeats 3800000
variable {σ : Type} {M : Machine σ} {s f : σ} {x y z u : Point σ}
   {a b : Bool} {l t : Log σ} {r g : ℕ → σ} {m n i j : ℕ}

open TerminalRank

def left (s : σ) (i : ℕ) : Point σ :=
  ⟨s,-(wall i:ℤ), fun p => decide (-(wall i:ℤ) ≤ p ∧ p<0)⟩

def right (s : σ) (j : ℕ) : Point σ :=
  ⟨s,0,fun p => decide (0≤p ∧ p≠6*(j:ℤ)+3 ∧ p≤6*(j:ℤ)+7)⟩

def halves (s : σ) (i j : ℕ) (b : Bool) :=
  if b then left s i else right s j

lemma initialParts (s : σ) (i j : ℕ) : begins (halves s i j)
    (tr (-(wall i:ℤ)) (input s (size (i+j)) 3)) := by
  have a : On 0 true (tr (-(wall i:ℤ)) (input s (size (i+j)) 3)).h := by
    simp [tr,On,input,absAt,wall]; omega
  refine ⟨a,?_,?_⟩
  · simp only [halves,↓reduceIte,left,room,input,tr,absAt,pair,Point.mk.injEq]
    refine ⟨trivial,by simp,?_⟩
    funext p
    by_cases g : On 0 true p
    · rw [mask,paste,ite_eq_left g,decide_eq_decide]
      simp [On] at g
      unfold size wall
      omega
    rw [mask,paste,ite_eq_right g,decide_eq_false_iff_not]
    simp [On] at g
    omega
  change (right s j).t=mask 0 false (tr (-(wall i:ℤ)) (input s (size (i+j)) 3)).t
  funext p
  by_cases g : On 0 false p
  · simp only [right,tr,input,absAt,pair]
    rw [mask,paste,ite_eq_left g,decide_eq_decide]
    simp [On] at g
    unfold size wall
    omega
  simp only [right]
  rw [mask,paste,ite_eq_right g,decide_eq_false_iff_not]
  simp [On] at g
  omega

lemma live (F : Cinema M s f) (H : matchesRay (transcript F i j) r) :
    Complete M (halves s i j) r (transcript F i j).length (finish F i j) := by
  let mov := F (i+j)
  have cw : word 0 (shift (-(wall i:ℤ)) mov.log) = transcript F i j := by
    simpa only [add_neg_cancel,transcript] using shift_word (-(wall i:ℤ)) (wall i) mov.log
  have e := mov.route.translate (-(wall i:ℤ))
  have last : cell M (tr (-(wall i:ℤ)) mov.endPt)=none :=
    noStep.mp (by rw [trRel];exact noStep.mpr mov.halt)
  rw [←cw]
  exact complete (initialParts s i j) e last (by rwa [cw])

lemma finish_tape (F : Cinema M s f) (i j : ℕ) (p : ℤ) :
    (finish F i j).t p = decide (p=(finish F i j).h-1 ∨
      ((finish F i j).h+1≤p ∧ p≤(finish F i j).h+total (i+j))) := by
  have h : rel (finish F i j)=out f (total (i+j)) :=
    (trRel _ _).trans (F (i+j)).result
  have e := congrFun (congrArg (@Prod.snd σ Tape) h) (p-(finish F i j).h)
  simp only [rel,out,sub_add_cancel] at e
  rw [e,decide_eq_decide]
  omega

def tailEnd (F : Cinema M s f) (i j : ℕ) := (finish F i j).h + total (i+j)

lemma unique_size (F : Cinema M s f) {i' j' : ℕ}
    (eq : (finish F i j).h=(finish F i' j').h)
    (tails : (finish F i j).t (tailEnd F i j)=(finish F i' j').t (tailEnd F i j))
    (other : (finish F i' j').t (tailEnd F i' j')=(finish F i j).t (tailEnd F i' j')) :
    i+j=i'+j' := by
  have h : 1≤total (i+j) := by unfold total;omega
  have h' : 1≤total (i'+j') := by unfold total;omega
  rw [finish_tape,finish_tape,decide_eq_decide] at tails other
  unfold tailEnd at tails other
  apply total_inj
  omega
#print axioms live
end CrossRay

-- BEGIN RayAgree
namespace CrossRay
open Sesame7Cuts Excursion HalfMemory Finset
set_option autoImplicit false
set_option maxHeartbeats 3800000
variable {σ : Type} {M : Machine σ} {s f : σ} {x y z u : Point σ}
   {a b : Bool} {l t : Log σ} {r g : ℕ → σ} {m n i j : ℕ}

variable {α : Type} {D : α → ℕ → σ} {F : Cinema M s f}
   {T i' j' : ℕ} {A A' : α}

def distinguishes (D : α → ℕ → σ) (T : ℕ) :=
  ∀ a b, (∀ n < T, D a n = D b n) → D a = D b

lemma finite_prefix [Fintype α] (D : α → ℕ → σ) : ∃ T, distinguishes D T := by
  classical
  have pick (p : α × α) : ∃ i, D p.1 ≠ D p.2 → D p.1 i ≠ D p.2 i := by
    by_cases eq : D p.1 = D p.2
    · exact ⟨0,fun z => (z eq).elim⟩
    obtain ⟨i,u⟩ := Function.ne_iff.mp eq
    exact ⟨i,fun _ => u⟩
  choose test ht using pick
  refine ⟨univ.sup test+1,?_⟩
  intro a b h
  by_contra e
  have le := le_sup (f:=test) (mem_univ (a,b))
  exact ht (a,b) e (h _ (Nat.lt_succ_of_le le))

noncomputable def code (M : Machine σ) (s : σ) (D : α → ℕ → σ) (T j : ℕ)
    (A : α) (n : Fin T) : Option σ := signal M false (right s j) (D A) n.val

lemma equalAnswer (colors : code M s D T j=code M s D T j')
    (hn : n < T) (hp : ∀ t < n, D A t=D A' t) :
    signal M (turn n) (halves s i j (turn n)) (D A) n =
    signal M (turn n) (halves s i j' (turn n)) (D A') n := by
  rw [signal_eq hp]
  cases turn n
  · exact congrFun (congrFun colors A') ⟨n,hn⟩
  rfl

lemma lock (colors : code M s D T j=code M s D T j')
    (past : Complete M (halves s i j) (D A) m x)
    (fut : Complete M (halves s i j') (D A') n y) :
    ∀ u < T, u < m → u < n → D A u=D A' u := by
  intro u
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    intro h hm hn
    have eq := equalAnswer (i:=i) colors h (A:=A) (A':=A')
      (fun t ht => ih t ht (by omega) (by omega) (by omega))
    rw [past.past u hm,fut.past u hn] at eq
    exact Option.some.inj eq

lemma stop_equal (colors : code M s D T j=code M s D T j')
    (past : Complete M (halves s i j) (D A) m x)
    (fut : Complete M (halves s i j') (D A') n y)
    (h : m < T) : n ≤ m := by
  by_contra! lt
  have e := equalAnswer (i:=i) colors h (A:=A) (A':=A')
    (fun t ht => lock colors past fut t (by omega) ht (by omega))
  rw [past.stop,fut.past m lt] at e
  contradiction

lemma transfer (sep : distinguishes D T) (colors : code M s D T j=code M s D T j')
    (P : matchesRay (transcript F i j) (D A))
    (Q : matchesRay (transcript F i j') (D A')) :
    matchesRay (transcript F i j') (D A) := by
  have L := live F P
  have R := live F Q
  by_cases h : T ≤ (transcript F i j).length ∧ T ≤ (transcript F i j').length
  · have e := sep A A' (fun t ht => lock colors L R t ht (by omega) (by omega))
    rw [e]; exact Q
  intro t ht
  rw [Q t ht]
  have h1 := stop_equal colors L R
  have h2 := stop_equal colors.symm R L
  exact (lock colors L R t (by omega) (by omega) ht).symm

def covers (F : Cinema M s f) (D : α → ℕ → σ) :=
  ∀ i j, ∃ A : α, matchesRay (transcript F i j) (D A)

theorem common [Fintype α] [Fintype σ] (H : covers F D) :
    ∃ (V : Set ℕ) (key : ℕ → α), ThickColumn V ∧
       ∀ i, ∀ j ∈ V, matchesRay (transcript F i j) (D (key i)) := by
  classical
  obtain ⟨T,sep⟩ := finite_prefix D
  obtain ⟨c,dense⟩ := thick_color (code M s D T)
  obtain ⟨j₀,h₀⟩ := dense.infinite.nonempty
  choose key init using fun i => H i j₀
  refine ⟨_,key,dense,?_⟩
  intro i j hj
  obtain ⟨A,p⟩ := H i j
  have e : code M s D T j₀=c := h₀
  exact transfer sep (e.trans (Eq.symm hj)) (init i) p

#print axioms common
end CrossRay

-- BEGIN RayOnly
/- The stopping side cannot be the right half in a sufficiently rich
rectangle governed by a common stream. No timing bound is assumed. -/
namespace CrossRay
open Sesame7Cuts Excursion HalfMemory Finset
set_option autoImplicit false
set_option maxHeartbeats 3800000
variable {σ : Type} {M : Machine σ} {s f : σ} {x y z u : Point σ}
   {a b : Bool} {l t : Log σ} {r g : ℕ → σ} {m n i j : ℕ}
variable {F : Cinema M s f} {U V : Set ℕ} {i' j' : ℕ}

def lengthAt (F : Cinema M s f) (i j : ℕ) := (transcript F i j).length
def block (F : Cinema M s f) (U V : Set ℕ) (r : ℕ → σ) :=
  ∀ i ∈ U, ∀ j ∈ V, matchesRay (transcript F i j) r

lemma block.ok (H : block F U V r) (hi : i ∈ U) (hj : j ∈ V) :
    Complete M (halves s i j) r (lengthAt F i j) (finish F i j) :=
  live F (H i hi j hj)

lemma matchList {w v : List σ} (A : matchesRay w r) (B : matchesRay v r)
    (len : w.length=v.length) : w=v := by
  apply List.ext_getElem len
  intro t ht hu
  rw [A t ht,B t hu]

lemma rare_bound (G : Rules M s f) (H : block F U V r)
    (dense : ThickColumn V) (cap : ∀ i ∈ U, ∀ j ∈ V, lengthAt F i j ≤ m) :
    U.Finite := by
  by_contra h
  obtain ⟨z,a,b,inj,P⟩ := dense U h (m+2)
  let f₁ : Fin (m+2) → Fin (m+1) := fun i =>
    ⟨lengthAt F (a i) (b i), Nat.lt_succ_of_le (cap _ (P i).1 _ (P i).2.1)⟩
  have ord (i j : Fin (m+2)) (lt : a i < a j) (same : f₁ i=f₁ j) : False := by
    have e := noRepeat G F lt ((P i).2.2.trans (P j).2.2.symm)
    exact e (matchList (H _ (P i).1 _ (P i).2.1) (H _ (P j).1 _ (P j).2.1)
      (congrArg Fin.val same))
  have jj : Function.Injective f₁ := by
    intro i j e
    rcases lt_trichotomy (a i) (a j) with h|h|h
    · exact (ord i j h e).elim
    · exact inj h
    exact (ord j i h e.symm).elim
  have le := Fintype.card_le_of_injective f₁ jj
  simp at le

def Lend (F : Cinema M s f) (i j : ℕ) := turn (lengthAt F i j)=true

lemma left_no_later (H : block F U V r) (hi : i ∈ U) (hj : j ∈ V) (hk : j' ∈ V)
    (endL : Lend F i j) : lengthAt F i j' ≤ lengthAt F i j := by
  by_contra! late
  have act := (H.ok hi hj).stop
  have run := (H.ok hi hk).past _ late
  unfold Lend at endL
  rw [endL] at run act
  change signal M true (left s i) r _ = _ at run act
  exact (by rw [act] at run;contradiction)

lemma right_no_later (H : block F U V r) (hi : i ∈ U) (hk : i' ∈ U) (hj : j ∈ V)
    (endR : ¬ Lend F i j) : lengthAt F i' j ≤ lengthAt F i j := by
  by_contra! late
  have act := (H.ok hi hj).stop
  have run := (H.ok hk hj).past _ late
  have h : turn (lengthAt F i j)=false := Bool.eq_false_iff.mpr endR
  rw [h] at run act
  change signal M false (right s j) r _ = _ at run act
  exact (by rw [act] at run;contradiction)

lemma finish_right (H : block F U V r) (hi : i ∈ U) (hj : j ∈ V)
    (endR : ¬ Lend F i j) :
    query M false (right s j) r (lengthAt F i j) = room false (finish F i j) ∧
    0 ≤ (finish F i j).h := by
  have A := H.ok hi hj
  have h : turn (lengthAt F i j)=false := Bool.eq_false_iff.mpr endR
  have u := A.active
  have e := A.inside
  rw [h] at u e
  exact ⟨u,by simpa [On] using e⟩

lemma right_unique (H : block F U V r) (hi : i ∈ U) (hk : i' ∈ U) (hj : j ∈ V)
    (Y : ¬Lend F i j) (Z : ¬Lend F i' j) : i=i' := by
  have eq := le_antisymm (right_no_later H hk hi hj Z) (right_no_later H hi hk hj Y)
  obtain ⟨A,pa⟩ := finish_right H hi hj Y
  obtain ⟨B,pb⟩ := finish_right H hk hj Z
  rw [eq] at A
  have endEq := A.symm.trans B
  have data : mask 0 false (finish F i j).t=mask 0 false (finish F i' j).t :=
     congrArg Point.t endEq
  have hEnd := congrArg Point.h endEq
  have el := unique_size F (i:=i) (j:=j) (i':=i') (j':=j) hEnd
    (mask_eq.mp data _ (by simp [On,tailEnd];omega))
    (mask_eq.mp data.symm _ (by simp [On,tailEnd];omega))
  omega

theorem must_left (G : Rules M s f) (H : block F U V r)
    (dense : ThickColumn V) (inf : U.Infinite) (hi : i ∈ U) (hj : j ∈ V) :
    Lend F i j := by
  by_contra h
  have v := inf.sdiff (Set.finite_singleton i)
  apply v
  apply rare_bound (U:=U \ {i}) (m:=lengthAt F i j) G (F:=F) (r:=r)
    (fun u hu w hw => H _ hu.1 _ hw) dense
  rintro u ⟨hu,hne⟩ t ht
  have win : Lend F u j := by
    by_contra q
    exact hne (right_unique H hu hi hj q h)
  exact (left_no_later H hu hj ht win).trans (right_no_later H hi hu hj h)

#print axioms must_left
end CrossRay

-- BEGIN RayClean
namespace CrossRay
open Sesame7Cuts Excursion HalfMemory Finset
set_option autoImplicit false
set_option maxHeartbeats 3800000
variable {σ : Type} {M : Machine σ} {s f : σ} {x y z u : Point σ}
   {a b : Bool} {l t : Log σ} {r g : ℕ → σ} {m n i j : ℕ}
variable {F : Cinema M s f} {U V : Set ℕ} {i' j' : ℕ}

variable {base : ℕ}

structure RowPlay (F : Cinema M s f) (U V : Set ℕ) (r : ℕ → σ) (base : ℕ) : Prop where
  all : block F U V r
  here : base ∈ V
  west : ∀ i ∈ U, ∀ j ∈ V, Lend F i j

def place (F : Cinema M s f) (i j : ℕ) := (F (i+j)).endPt.h

noncomputable def slate (M : Machine σ) (s : σ) (r : ℕ → σ) (j n : ℕ) :=
   (phase M false (right s j) r n).t

lemma tailValue (F : Cinema M s f) (i j : ℕ) :
    tailEnd F i j=place F i j+6*(j:ℤ)+5+bonus (i+j) := by
  simp only [tailEnd,place,finish,tr,wall,total]
  omega

variable (P : RowPlay F U V r base) (hi : i ∈ U) (hj : j ∈ V)
include P hi hj
theorem RowPlay.length : lengthAt F i j=lengthAt F i base := by
  exact le_antisymm (left_no_later P.all hi P.here hj (P.west _ hi _ P.here))
    (left_no_later P.all hi hj P.here (P.west _ hi _ hj))

lemma RowPlay.freeze :
    room true (finish F i j)=room true (finish F i base) := by
  have u := (P.all.ok hi hj).active
  have v := (P.all.ok hi P.here).active
  have e : turn (lengthAt F i j)=true := P.west _ hi _ hj
  have e' : turn (lengthAt F i base)=true := P.west _ hi _ P.here
  rw [e,P.length hi hj] at u
  rw [e'] at v
  exact u.symm.trans v

lemma RowPlay.fixedPlace : place F i j=place F i base := by
  have h := congrArg Point.h (P.freeze hi hj)
  change (finish F i j).h=(finish F i base).h at h
  exact add_right_cancel h

lemma RowPlay.visible (h : base < j) : 0≤tailEnd F i j := by
  by_contra! gap
  have g : tailEnd F i base < 0 := by
    rw [tailValue] at gap ⊢
    rw [P.fixedPlace hi hj] at gap
    have n := smallBonus (i+base)
    omega
  have eq := P.freeze hi hj
  have t : mask 0 true (finish F i j).t=mask 0 true (finish F i base).t := congrArg Point.t eq
  have heq := congrArg Point.h eq
  have d := unique_size F (i:=i) (i':=i) (j:=j) (j':=base) heq
    (mask_eq.mp t _ (by simpa [On] using gap))
    (mask_eq.mp t.symm _ (by simpa [On] using g))
  omega

lemma RowPlay.lamp (p : ℤ) :
    slate M s r j (lengthAt F i base) p = decide (0≤p ∧ p≤tailEnd F i j) := by
  have v := (P.all.ok hi hj).passive
  have e : turn (lengthAt F i j)=true := P.west _ hi _ hj
  have h := (P.all.ok hi hj).inside
  rw [e,P.length hi hj] at v
  rw [e] at h
  change (phase M false (right s j) r (lengthAt F i base)).t=mask 0 false (finish F i j).t at v
  have neg : (finish F i j).h<0 := by simpa [On] using h
  unfold slate
  rw [v]
  by_cases lo : 0≤p
  · have o : On 0 false p := by simpa [On] using lo
    rw [mask,paste,ite_eq_left o,finish_tape,decide_eq_decide]
    unfold tailEnd
    omega
  have o : ¬ On 0 false p := by simpa [On] using lo
  simp [mask,paste,o,lo]

lemma RowPlay.read (hk : i' ∈ U) (gt : base < j) :
    slate M s r j (lengthAt F i base)=slate M s r j (lengthAt F i' base) ↔
    place F i base+bonus (i+j)=place F i' base+bonus (i'+j) := by
  have d := P.visible hi hj gt
  have d' := P.visible hk hj gt
  have one := tailValue F i j
  have two := tailValue F i' j
  rw [P.fixedPlace hi hj] at one
  rw [P.fixedPlace hk hj] at two
  constructor
  · intro same
    have t := congrFun same (tailEnd F i j)
    have t' := congrFun same (tailEnd F i' j)
    rw [P.lamp hi hj,P.lamp hk hj,decide_eq_decide] at t t'
    omega
  intro same
  funext x
  rw [P.lamp hi hj,P.lamp hk hj,decide_eq_decide]
  omega
#print axioms RowPlay.read
end CrossRay

-- BEGIN RayCycle
/- If a finite sequence of possible terminal times in a driven right half
contains an exact phase repeat, then only finitely many right-tape vectors
can be observed, simultaneously over every column. No time budget is used. -/
namespace CrossRay
open Sesame7Cuts Excursion HalfMemory Finset
set_option autoImplicit false
set_option maxHeartbeats 3800000
variable {σ : Type} {M : Machine σ} {s f : σ} {x y z u : Point σ}
   {a b : Bool} {l t : Log σ} {r g : ℕ → σ} {m n i j : ℕ}
variable {F : Cinema M s f} {U V : Set ℕ} {i' j' : ℕ}

def rayTail (r : ℕ → σ) (n : ℕ) : ℕ → σ := fun i => r (n+i)
def finitelyDriven (r : ℕ → σ) : Prop := (Set.range (rayTail r)).Finite

lemma futureEq {h : ℕ} (e : rayTail r m=rayTail r n)
    (tm : turn m=true) (tn : turn n=true)
    (same : slate M s r j m=slate M s r j n) :
    slate M s r j (m+h)=slate M s r j (n+h) := by
  cases h with
  | zero => exact same
  | succ h =>
    suffices phase M false (right s j) r (m+(h+1)) =
        phase M false (right s j) r (n+(h+1)) from congrArg Point.t this
    induction h with
    | zero =>
      have eq : r m = r n := congrFun e 0
      unfold slate at same
      simp only [phase,shiftSide,tm,tn,
        Bool.false_eq_true, ↓reduceIte,eq,same]
    | succ h ih =>
      have eq : r (m+(h+1))=r (n+(h+1)) := congrFun e (h+1)
      have tt : turn (m+(h+1))=turn (n+(h+1)) := by
        unfold turn at *
        simp only [decide_eq_true_eq] at tm tn
        rw [show (m+(h+1))%2=(n+(h+1))%2 by omega]
      rw [←Nat.add_assoc m (h+1) 1,←Nat.add_assoc n (h+1) 1,phase,phase,ih,eq,tt]

theorem uniformShift {β : Type} {f : ℕ → β} {K : ℕ} (p : m < n) (bound : n ≤ K)
    (loop : ∀ t, f (m+t)=f (n+t)) (i : ℕ) :
    f (K+i)=f (K+i+K.factorial) := by
  have step (t : ℕ) : f (K+i+t)=f (K+i+t+(n-m)) := by
    simpa only [show m+(K+i+t-m)=K+i+t by omega,
      show n+(K+i+t-m)=K+i+t+(n-m) by omega] using loop (K+i+t-m)
  obtain ⟨d,h⟩ := Nat.dvd_factorial (show 0 < n-m by omega) (show n-m≤K by omega)
  rw [h]
  clear h
  induction d with
  | zero => simp
  | succ t ih => rw [Nat.mul_succ,←Nat.add_assoc,←step,←ih]

lemma finite_ticks {β : Type} (f : ℕ → β) (K : ℕ)
    (h : ∀ t, f (K+t)=f (K+t+K.factorial)) : (Set.range f).Finite := by
  have lift (i : ℕ) : ∃ j < K+K.factorial, f i=f j := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      by_cases lt : i < K+K.factorial
      · exact ⟨i,lt,rfl⟩
      have pos := Nat.factorial_pos K
      obtain ⟨j,small,e⟩ := ih (i-K.factorial) (by omega)
      refine ⟨j,small,?_⟩
      have u := h (i-K.factorial-K)
      rw [show K+(i-K.factorial-K)=i-K.factorial by omega,
         show i-K.factorial+K.factorial=i by omega] at u
      exact u.symm.trans e
  apply (Set.finite_range (fun i : Fin (K+K.factorial) => f i.val)).subset
  rintro _ ⟨i,rfl⟩
  obtain ⟨j,small,eq⟩ := lift i
  exact ⟨⟨j,small⟩,eq.symm⟩

theorem infinite_fibre {α β : Type} {U : Set α} (H : U.Infinite)
    (c : α → β) (fin : (Set.range c).Finite) :
    ∃ (V : Set α), V ⊆ U ∧ V.Infinite ∧ ∀ i ∈ V, ∀ j ∈ V, c i=c j := by
  classical
  let f : ↥U → ↥(Set.range c) := fun u => ⟨c u,_,rfl⟩
  let _ := fin.fintype
  let _ := H.to_subtype
  obtain ⟨x,inf⟩ := Finite.exists_infinite_fiber f
  let V : Set α := {i | i∈U ∧ c i=x.val}
  let e : ↥(f ⁻¹' {x}) → ↥V := fun p =>
    ⟨p.val.val,p.val.property,congrArg Subtype.val (show f p.val=x from p.property)⟩
  have inj : Function.Injective e := by
    intro i j h
    have e' := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext e')
  have vv : Infinite ↥V := Infinite.of_injective e inj
  exact ⟨V,fun _ h => h.1,Set.infinite_coe_iff.mp vv,fun _ h _ g => h.2.trans g.2.symm⟩

#print axioms futureEq
#print axioms uniformShift
end CrossRay

-- BEGIN RayTriple
namespace CrossRay
open Sesame7Cuts Excursion HalfMemory Finset
set_option autoImplicit false
set_option maxHeartbeats 3800000
variable {σ : Type} {M : Machine σ} {s f : σ} {x y z u : Point σ}
   {a b : Bool} {l t : Log σ} {r g : ℕ → σ} {m n i j : ℕ}
variable {F : Cinema M s f} {U V : Set ℕ} {i' j' : ℕ}

variable {base : ℕ}
noncomputable def Layer (M : Machine σ) (s : σ) (r : ℕ → σ) (V : Set ℕ) (t : ℕ) : ↥V → Tape :=
  fun j => slate M s r j.val t

theorem layer_bound (G : Rules M s f) (P : RowPlay F U V r base)
    (dense : ThickColumn V) (inf : U.Infinite) (reg : finitelyDriven r) :
    (Set.range (Layer M s r V)).Finite := by
  classical
  let tm (i) := lengthAt F i base
  obtain ⟨W,sub,infinite,same⟩ := infinite_fibre inf (fun i => rayTail r (tm i))
    (reg.subset (by rintro _ ⟨i,rfl⟩;exact ⟨_,rfl⟩))
  obtain ⟨z,a,b,inj,E⟩ := dense W infinite 3
  have rows (i) : a i ∈ U := sub (E i).1
  have even (i) : turn (tm (a i))=true := P.west _ (rows i) _ P.here
  have eqHead (i) : place F (a i) base=(F z).endPt.h := by
    rw [←P.fixedPlace (rows i) (E i).2.1]
    unfold place;rw [(E i).2.2]
  have sameTime (i) : lengthAt F (a i) (b i) = tm (a i) :=
    P.length (rows i) (E i).2.1
  have diff (i j) (lt : a i < a j) (e : tm (a i)=tm (a j)) : False := by
    have t := noRepeat G F lt ((E i).2.2.trans (E j).2.2.symm)
    apply t
    exact matchList (P.all _ (rows i) _ (E i).2.1) (P.all _ (rows j) _ (E j).2.1)
      ((sameTime i).trans (e.trans (sameTime j).symm))
  let K := univ.sup (fun i => tm (a i))
  apply finite_ticks _ K
  intro t
  funext v
  have possible (i : Fin 3) : bonus (a i+v.val)=0 ∨ bonus (a i+v.val)=2 :=
    smallBonus _
  have pair : ∃ i j, i≠j ∧ bonus (a i+v.val)=bonus (a j+v.val) := by
    by_cases e : bonus (a 0+v.val)=bonus (a 1+v.val)
    · exact ⟨0,1,by decide,e⟩
    by_cases d : bonus (a 0+v.val)=bonus (a 2+v.val)
    · exact ⟨0,2,by decide,d⟩
    have s₀ := possible 0
    have s₁ := possible 1
    have s₂ := possible 2
    exact ⟨1,2,by decide,by omega⟩
  obtain ⟨i,j,ne,sym⟩ := pair
  have neq : tm (a i)≠tm (a j) := by
    intro e
    rcases lt_trichotomy (a i) (a j) with lt|eq|gt
    · exact diff _ _ lt e
    · exact ne (inj eq)
    exact diff _ _ gt e.symm
  have tapes : slate M s r v.val (tm (a i)) = slate M s r v.val (tm (a j)) := by
    funext p
    unfold tm
    rw [P.lamp (rows i) v.property,P.lamp (rows j) v.property,
       tailValue,tailValue,P.fixedPlace (rows i) v.property,P.fixedPlace (rows j) v.property,
       eqHead,eqHead,sym]
  have eq := same _ (E i).1 _ (E j).1
  have bound (i) : tm (a i) ≤ K := le_sup (f:=fun i => tm (a i)) (mem_univ i)
  rcases lt_or_gt_of_ne neq with lt|gt
  · exact uniformShift (f:=slate M s r v.val) lt (bound j)
      (fun _ => futureEq eq (even _) (even _) tapes) _
  exact uniformShift (f:=slate M s r v.val) gt (bound i)
    (fun _ => futureEq (Eq.symm eq) (even _) (even _) tapes.symm) _
#print axioms layer_bound
end CrossRay

-- BEGIN RayWeave
/- Repetition would leave only finitely many row functions; on the other
hand Dirichlet's theorem distinguishes any two columns. -/
namespace CrossRay
open Sesame7Cuts Excursion HalfMemory Finset
set_option autoImplicit false
set_option maxHeartbeats 3800000
variable {σ : Type} {M : Machine σ} {s f : σ} {x y z u : Point σ}
   {a b : Bool} {l t : Log σ} {r g : ℕ → σ} {m n i j : ℕ}
variable {F : Cinema M s f} {U V : Set ℕ} {i' j' : ℕ}


theorem finite_under {ι α β : Type} {a : ι → α} {b : ι → β}
    (fin : (Set.range a).Finite) (eq : ∀ i j, a i=a j → b i=b j) :
    (Set.range b).Finite := by
  let _ := fin.fintype
  let h : ↥(Set.range a) → β := fun x => b x.property.choose
  apply (Set.finite_range h).subset
  rintro _ ⟨i,rfl⟩
  let u : ↥(Set.range a) := ⟨a i,i,rfl⟩
  exact ⟨u,eq _ _ u.property.choose_spec⟩

def bin (n : ℕ) : Bool := decide (bonus n=2)

lemma bin_iff : bin i=bin j ↔ bonus i=bonus j := by
  have a := smallBonus i
  have b := smallBonus j
  rw [bin,bin,decide_eq_decide]
  omega

def line (W : Set ℕ) (i : ℕ) (j : ↥W) := bin (i+j.val)
def raised (V : Set ℕ) (base : ℕ) := {j | j∈V ∧ base < j}

lemma upperTail {base : ℕ} (inf : V.Infinite) : (raised V base).Infinite := by
  have t := inf.sdiff (Set.finite_Iic base)
  apply t.mono
  rintro j ⟨h,e⟩
  exact ⟨h,lt_of_not_ge e⟩

theorem finite_group (G : Rules M s f) (D : block F U V r)
    (dense : ThickColumn V) {base : ℕ} (mem : base ∈ V)
    (reg : finitelyDriven r) : (line (raised V base) '' U).Finite := by
  classical
  by_cases fin : U.Finite
  · exact fin.image _
  have P : RowPlay F U V r base := ⟨D,mem,fun _ hi _ hj => must_left G D dense fin hi hj⟩
  have tapeFin := layer_bound G P dense fin reg
  obtain ⟨w,hw,gt⟩ := dense.infinite.exists_gt base
  let code : ↥U → (↥V → Tape) × Bool := fun i =>
    (Layer M s r V (lengthAt F i base),bin (i.val+w))
  have key : (Set.range code).Finite := by
    apply (tapeFin.prod (Set.finite_univ (α:=Bool))).subset
    rintro _ ⟨i,rfl⟩
    exact ⟨⟨_,rfl⟩,Set.mem_univ _⟩
  have step (i j : ↥U) (eq : code i=code j) :
      line (raised V base) i.val=line (raised V base) j.val := by
    obtain ⟨u,z⟩ := Prod.mk.inj eq
    have v := bin_iff.mp z
    have e := (P.read i.property hw j.property gt).mp (congrFun u ⟨w,hw⟩)
    rw [v] at e
    have p := add_right_cancel e
    funext d
    have h := (P.read i.property d.property.1 j.property d.property.2).mp
      (congrFun u ⟨d.val,d.property.1⟩)
    rw [p] at h
    exact bin_iff.mpr (by exact_mod_cast add_left_cancel h)
  apply (finite_under (b:=fun i : ↥U => line (raised V base) i.val) key step).subset
  rintro _ ⟨i,h,rfl⟩
  exact ⟨⟨i,h⟩,rfl⟩

theorem not_finite (W : Set ℕ) (h : W.Infinite) :
    ¬ (Set.range (line W)).Finite := by
  intro fin
  let X := Set.range (line W)
  let _ := fin.fintype
  let code : ↥W → (↥X → Bool) := fun j row => row.val j
  have inj : Function.Injective code := by
    intro i j e
    apply Subtype.ext
    apply distinct_cols
    intro t
    exact bin_iff.mp (congrFun e ⟨line W t,t,rfl⟩)
  exact h (Set.finite_coe_iff.mp (Finite.of_injective code inj))

/-- The actual crossings at left cuts of C(6n+6,3) cannot all be
    prefixes in any finite list of ultimately periodic streams. -/
theorem beyond [Fintype σ] {α : Type} [Fintype α] (G : Rules M s f)
    (F : Cinema M s f) (D : α → ℕ → σ) (reg : ∀ a, finitelyDriven (D a)) :
    ¬ covers F D := by
  classical
  intro cv
  obtain ⟨V,key,dense,B⟩ := common cv
  obtain ⟨base,mem⟩ := dense.infinite.nonempty
  let W := raised V base
  let X := fun a => {i | key i=a}
  have small (a : α) : (line W '' X a).Finite := by
    refine finite_group G (F:=F) (U:=X a) ?_ dense mem (reg a)
    intro i hi j hj
    change key i=a at hi
    rw [←hi]
    exact B i j hj
  apply not_finite W (upperTail dense.infinite)
  apply (Set.finite_iUnion small).subset
  rintro _ ⟨i,rfl⟩
  exact Set.mem_iUnion.mpr ⟨key i,i,rfl,rfl⟩
#print axioms finite_group
#print axioms beyond
end CrossRay

-- BEGIN RayResult
/- No externally supplied terminal marker is used in the conflict.
Any missing matrix entries can be filled arbitrarily, even over a finite field. -/
namespace CrossRay
open Sesame7Cuts Excursion HalfMemory Finset
set_option autoImplicit false
set_option maxHeartbeats 3800000
variable {σ : Type} {M : Machine σ} {s f : σ} {x y z u : Point σ}
   {a b : Bool} {l t : Log σ} {r g : ℕ → σ} {m n i j : ℕ}

open Motor
variable [Fintype σ] {α : Type} [Fintype α]

theorem conflict (G : Rules M s f) (F : Cinema M s f) (d : ℕ) (tick : α → α) (init : α) :
    ∃ i j, Conflict s tick init d (transcript F i j) := by
  classical
  by_contra! free
  let D := fun E : Engine α σ d => emit tick init E
  have reg : ∀ e, finitelyDriven (D e) := fun e => drive tick init e
  exact beyond G F D reg (fun i j => build s tick init _ (free i j))

theorem parityTick (t : ℕ) : (Bool.not^[t]) true = turn t := by
  induction t with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,turn_succ]

def collision (w : List σ) (d : ℕ) :=
  ∃ i j, i≠j ∧ turn i=turn j ∧
    ∃ (hi : i+d < w.length) (hj : j+d < w.length),
      (∀ t (ht : t < d), w[i+t]'(by omega)=w[j+t]'(by omega)) ∧ w[i+d]≠w[j+d]

omit [Fintype σ] in
theorem explicit (A : Conflict s Bool.not true n (word (wall i) l)) :
    collision (word (wall i) l) n := by
  obtain ⟨u,v,h,g,e,d⟩ := A
  obtain ⟨p,q⟩ := Prod.mk.inj e
  have a := parityTick u
  have b := parityTick v
  refine ⟨u,v,fun eq => d (by rw [eq]),a.symm.trans (p.trans b),h,g,?_,?_⟩
  · intro t ht
    have f := congrFun q ⟨t,ht⟩
    simpa only [panel,existing s _ (show u+t < (word (wall i) l).length by omega),
      existing s _ (show v+t < (word (wall i) l).length by omega)] using f
  rwa [existing s _ h,existing s _ g] at d

def Spec [DecidableEq σ] (M : Machine σ) (s f : σ) (d : ℕ) :=
  ∃ (n i : ℕ) (l : Log σ) (y : Point σ),
    i ≤ n ∧ Path M (input s (size n) 3) l y ∧ rel y=out f (total n) ∧ cell M y=none ∧
    collision (word (wall i) l) d ∧ ∃ c, Full (word (wall i) l) c d

theorem unbounded [DecidableEq σ] (G : Rules M s f) (d : ℕ) : Spec M s f d := by
  let F : Cinema M s f := fun n => Classical.choice (movies G n)
  obtain ⟨i,j,p⟩ := conflict G F d Bool.not true
  let A := F (i+j)
  have w : Conflict s Bool.not true d (word (wall i) A.log) := p
  exact ⟨_,_,_,_,Nat.le_add_right i j,A.route,A.result,A.halt,explicit w,consequence w⟩

theorem nineteen [DecidableEq σ] (G : Rules M s f) : Spec M s f 18 := unbounded G 18

#print axioms conflict
#print axioms unbounded
#print axioms nineteen
end CrossRay

-- BEGIN RaySpread

/- A collision in a real word forces a long consecutive interval
   of mutually incompatible future continuations, without completion. -/
namespace CrossRay
open Sesame7Cuts Excursion Finset Motor
set_option autoImplicit false
set_option maxHeartbeats 3600000
variable {σ : Type} {M : Machine σ} {s f : σ} {w : List σ} {t u D d m a b : ℕ}

/-- A positive shift by at most m repeats the final section, including
the last real observation. -/
def Echo (r : ℕ → σ) (t m D : ℕ) := ∃ p, 0 < p ∧ p ≤ m ∧
  ∀ j, m ≤ j → j ≤ D → r (t+j)=r (t+(j-p))

theorem break_echo {r : ℕ → σ} (cap : 2*m ≤ D)
    (same : ∀ j, j < D → r (t+j)=r (u+j)) (diff : r (t+D)≠r (u+D)) :
    ¬Echo r t m D ∨ ¬Echo r u m D := by
  by_contra! both
  obtain ⟨⟨p,pp,bp,P⟩,⟨q,pq,bq,Q⟩⟩ := both
  apply diff
  calc
    r (t+D) = r (t+(D-p)) := P D (by omega) le_rfl
    _ = r (u+(D-p)) := same _ (by omega)
    _ = r (u+(D-p-q)) := Q _ (by omega) (by omega)
    _ = r (t+(D-p-q)) := (same _ (by omega)).symm
    _ = r (t+(D-q-p)) := by rw [show D-p-q=D-q-p by omega]
    _ = r (t+(D-q)) := (P _ (by omega) (by omega)).symm
    _ = r (u+(D-q)) := same _ (by omega)
    _ = r (u+D) := (Q D (by omega) le_rfl).symm

def forks (r : ℕ → σ) (a b j : ℕ) : Prop :=
  (∀ h, h < j → r (a+h)=r (b+h)) ∧ r (a+j)≠r (b+j)

lemma Echo.first {r : ℕ → σ} (h : ¬Echo r t m D) (lt : a < b) (hb : b ≤ m) :
    ∃ j, b+j ≤ D ∧ forks r (t+a) (t+b) j := by
  classical
  have ex : ∃ j, b+j ≤ D ∧ r (t+a+j) ≠ r (t+b+j) := by
    by_contra! no
    apply h
    refine ⟨b-a,by omega,by omega,?_⟩
    intro i l u
    have q := (no (i-b) (by omega)).symm
    rwa [show t+b+(i-b)=t+i by omega,show t+a+(i-b)=t+(i-(b-a)) by omega] at q
  obtain ⟨bound,ne⟩ := Nat.find_spec ex
  refine ⟨Nat.find ex,bound,?_,ne⟩
  intro h' less
  by_contra dif
  exact Nat.find_min ex less ⟨by omega,dif⟩

theorem consecutive (h : collision w D) (x : σ) (cap : 2*m ≤ D) :
    ∃ t, t+D < w.length ∧ ¬ Echo (atTime x w) t m D := by
  obtain ⟨i,j,_,_,hi,hj,same,diff⟩ := h
  have good (e) (l : e < D) :
      atTime x w (i+e)=atTime x w (j+e) := by
    rw [existing x _ (by omega),existing x _ (by omega),same e l]
  have ne : atTime x w (i+D)≠atTime x w (j+D) := by
    rwa [existing x _ hi,existing x _ hj]
  rcases break_echo cap good ne with n|n
  · exact ⟨i,hi,n⟩
  exact ⟨j,hj,n⟩

/-- All the indicated starts have the same observed label, direction,
and outgoing d+1 letters. Any two subsequently disagree while both
crossing streams are still live. -/
def Branches {α : Type} (r : ℕ → σ) (len d : ℕ) (tag : ℕ → α) (S : Finset ℕ) : Prop :=
  (∀ i ∈ S, i+d<len) ∧ ∀ a ∈ S, ∀ b ∈ S, a < b →
    tag a=tag b ∧ turn a=turn b ∧ (∀ j, j ≤ d → r (a+j)=r (b+j)) ∧
    ∃ j, d < j ∧ b+j<len ∧ forks r a b j

def need (σ α : Type) [Fintype σ] [Fintype α] (d R : ℕ) :=
  Fintype.card (α × Bool × (Fin (d+1) → σ)) * R

theorem fork_many {α : Type} [Fintype α] [Fintype σ] {R : ℕ}
    (h : collision w D) (x : σ) (cap : 2*need σ α d R+d ≤ D) (tag : ℕ → α) :
    ∃ S : Finset ℕ, R < S.card ∧ Branches (atTime x w) w.length d tag S := by
  classical
  let m := need σ α d R
  have hc : 2*m+d ≤ D := cap
  obtain ⟨t,hi,ne⟩ := consecutive (m:=m) h x (by omega)
  let key := fun i => (tag (t+i),turn (t+i),panel x (d+1) w (t+i))
  obtain ⟨c,_,e⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s:=range (m+1)) (t:=univ) (f:=key) (n:=R) (fun _ _ => mem_univ _)
    (by rw [card_univ,card_range]; exact Nat.lt_succ_self m)
  let V := (range (m+1)).filter fun i => key i=c
  have splitMem : ∀ i ∈ V, i ≤ m ∧ key i=c := by simp [V]
  refine ⟨V.image (t+·),?_,?_,?_⟩
  · rw [card_image_of_injective _ (fun _ _ => Nat.add_left_cancel)]
    exact e
  · intro i h
    obtain ⟨p,pv,rfl⟩ := mem_image.mp h
    have := (splitMem _ pv).1
    omega
  intro a ha b hb lt
  obtain ⟨p,pv,rfl⟩ := mem_image.mp ha
  obtain ⟨q,qv,rfl⟩ := mem_image.mp hb
  obtain ⟨_,e₁⟩ := splitMem _ pv
  obtain ⟨qb,e₂⟩ := splitMem _ qv
  obtain ⟨A,B⟩ := Prod.mk.inj (e₁.trans e₂.symm)
  obtain ⟨T,H⟩ := Prod.mk.inj B
  have eq (j) (l : j ≤ d) :
      atTime x w (t+p+j) = atTime x w (t+q+j) := congrFun H ⟨j,by omega⟩
  obtain ⟨j,l,J⟩ := Echo.first ne (show p<q by omega) qb
  exact ⟨A,T,eq,j,lt_of_not_ge (fun z => J.2 (eq j z)),by omega,J⟩

#print axioms break_echo
#print axioms consecutive
#print axioms fork_many
end CrossRay

-- BEGIN RayPoint
namespace CrossRay
open Sesame7Cuts Excursion Finset Motor HalfMemory
set_option autoImplicit false
set_option maxHeartbeats 3600000
variable {σ : Type} {M : Machine σ} {s f : σ} {x y z u : Point σ}
  {l t : Log σ} {b : Bool} {i j k d : ℕ} {r : ℕ → σ} {U : Bool → Point σ}

lemma concatPath (H : Path M x l z) (J : Path M z t y) : Path M x (l++t) y := by
  induction H with
  | nil => exact J
  | more h _ ih => exact .more h (ih J)

lemma beforeNext (P : Path M x l y) (start : On 0 b x.h)
    (succ : word 0 l ≠ []) :
    ∃ u v a w, l=a++ed u v::w ∧ Path M x a u ∧ Jump M u v ∧
      Path M v w y ∧ word 0 a=[] ∧ (ed u v).1=0 ∧ Leg M 0 b x v ∧ ¬On 0 b v.h := by
  induction P with
  | nil => simp at succ
  | @more x z y t J tailPath ih =>
    rw [word_cons] at succ
    have adj := J.adj
    by_cases next : On 0 b z.h
    · have notcross : (ed x z).1 ≠ 0 := by
        cases b <;> simp [On,ed] at start next ⊢ <;>omega
      rw [ite_eq_right notcross] at succ
      obtain ⟨u,v,a,w,e,A,B,C,E,F,G,H⟩ := ih next succ
      exact ⟨u,v,ed x z::a,w,by simp [e],.more J A,B,C,
        by rw [word_cons,ite_eq_right notcross,E],F,.go start J G,H⟩
    refine ⟨x,z,[],t,rfl,.nil x,J,?_,rfl,?_,.go start J (.endAt (.inl next)),next⟩
    · exact tailPath
    cases b <;> simp [On,ed] at start next ⊢ <;>omega

def Arrival (M : Machine σ) (x : Point σ) (l : Log σ) (y : Point σ)
    (i : ℕ) (v : Point σ) :=
  ∃ u a w, l=a++ed u v::w ∧ Path M x a u ∧ Jump M u v ∧
    Path M v w y ∧ (word 0 a).length=i ∧ (ed u v).1=0

lemma arrival (B : begins U x) (P : Path M x l y)
    (W : matchesRay (word 0 l) r) (lt : i < (word 0 l).length) :
    ∃ v, Arrival M x l y i v ∧ v.q=r i ∧ v.h=gate 0 (turn (i+1)) ∧ ready M U r (i+1) v := by
  have pieces (k) (le : k ≤ (word 0 l).length) :
      ∃ z a t, l=a++t ∧ Path M x a z ∧ Path M z t y ∧ (word 0 a).length=k ∧
        word 0 t=(word 0 l).drop k ∧ ready M U r k z := by
    induction k with
    | zero => exact ⟨x,[],l,rfl,.nil _,P,rfl,rfl,B⟩
    | succ k ih =>
      obtain ⟨z,a,t,e,A,T,c,D,H⟩ := ih (by omega)
      rw [List.drop_eq_getElem_cons le,W k le] at D
      obtain ⟨u,v,g,w,eq,Q,J,L,N,O,K,X⟩ := beforeNext T H.1 (by simp [D])
      have p : word 0 t=v.q::word 0 w := by
        rw [eq,show word 0 (g++ed u v::w)=word 0 g++word 0 (ed u v::w)
            from List.filterMap_append,N,word_cons,ite_eq_left O]
        rfl
      obtain ⟨hh,tail⟩ := List.cons.inj (p.symm.trans D)
      refine ⟨v,a++g++[ed u v],w,?_,concatPath (concatPath A Q) (.more J (.nil _)),L,?_,
        tail,H.next K X hh⟩
      · simp [e,eq]
      rw [show word 0 (a++g++[ed u v])=word 0 (a++g)++word 0 [ed u v]
          from List.filterMap_append,
        show word 0 (a++g)=word 0 a++word 0 g from List.filterMap_append,N,
        word_cons,ite_eq_left O,word_nil]
      simp [c]
  obtain ⟨z,a,t,e,A,T,c,D,H⟩ := pieces i lt.le
  rw [List.drop_eq_getElem_cons lt,W i lt] at D
  obtain ⟨u,v,g,w,eq,Q,J,L,N,O,K,X⟩ := beforeNext T H.1 (by simp [D])
  have p : word 0 t=v.q::word 0 w := by
    rw [eq,show word 0 (g++ed u v::w)=word 0 g++word 0 (ed u v::w)
        from List.filterMap_append,N,word_cons,ite_eq_left O]
    rfl
  have hh := (List.cons.inj (p.symm.trans D)).1
  refine ⟨v,⟨u,a++g,w,by simp [e,eq],concatPath A Q,J,L,?_,O⟩,hh,
    by rw [turn_succ];exact exitHead K H.1 X,H.next K X hh⟩
  rw [show word 0 (a++g)=word 0 a++word 0 g from List.filterMap_append,
    N,List.append_nil,c]

lemma ready.data {v : Point σ} (H : ready M U r i v) (b : Bool) :
    (phase M b (U b) r i).t=mask 0 b v.t := by
  by_cases h : b=turn i
  · rw [h,H.2.1];rfl
  have h' : b= !(turn i) := by cases z : turn i <;> cases b <;> simp [z] at h ⊢
  rw [h'];exact H.2.2

#print axioms arrival
end CrossRay

-- BEGIN RayTell
namespace CrossRay
open Sesame7Cuts Excursion Finset Motor HalfMemory
set_option autoImplicit false
set_option maxHeartbeats 3800000
variable {σ : Type} {M : Machine σ} {s f : σ} {x y z u : Point σ}
  {l t : Log σ} {b : Bool} {i j k d D : ℕ} {r : ℕ → σ} {U : Bool → Point σ}

lemma carryTurn (h : turn i=turn j) (p : ℕ) : turn (i+p)=turn (j+p) := by
  induction p with
  | zero => exact h
  | succ p ih => rw [←Nat.add_assoc,←Nat.add_assoc,turn_succ,turn_succ,ih]

/-- Replay driven by identical messages up to a disagreement, on just one side. -/
lemma carryPhase (h : turn i=turn j) (same : ∀ l, l<k → r (i+l)=r (j+l))
    (seed : (phase M b x r (i+1)).t=(phase M b x r (j+1)).t)
    (z : ℕ) (pos : 0 < z) (bound : z≤k) :
    (phase M b x r (i+z)).t=(phase M b x r (j+z)).t ∧
      (b=turn (i+z) → phase M b x r (i+z)=phase M b x r (j+z)) := by
  induction z with
  | zero => omega
  | succ z ih =>
    rw [←Nat.add_assoc,←Nat.add_assoc,turn_succ,phase,phase,
      ←carryTurn h,←same z (by omega)]
    by_cases act : b=turn (i+z)
    · have ne : b≠ !(turn (i+z)) := by rw [act];cases turn (i+z) <;> decide
      by_cases p : z=0
      · subst z
        refine ⟨?_,fun h => (ne h).elim⟩
        have sr := same 0 (by omega)
        simp only [Nat.add_zero] at sr act ⊢
        rw [phase,phase,←h,←sr] at seed
        exact seed
      rw [(ih (by omega) (by omega)).2 act]
      exact ⟨rfl,fun _ => rfl⟩
    simp only [shiftSide,ite_eq_right act]
    by_cases p : z=0
    · subst z
      have sr := same 0 (by omega)
      simp only [Nat.add_zero] at sr act ⊢
      rw [phase,phase,←h,←sr] at seed
      simp only [shiftSide,ite_eq_right act] at seed
      rw [seed]
      exact ⟨rfl,fun _ => rfl⟩
    rw [(ih (by omega) (by omega)).1]
    exact ⟨rfl,fun _ => rfl⟩

lemma sender {L : ℕ} (E : Complete M U r L y) (h : turn i=turn j)
    (A : ready M U r (i+1) x) (B : ready M U r (j+1) z)
    (pos : 0<k) (I : i+k<L) (J : j+k<L) (diff : forks r i j k) :
    ∃ p, On 0 (turn (i+k)) p ∧ x.t p≠z.t p := by
  by_contra! no
  let side := turn (i+k)
  have e : mask 0 side x.t=mask 0 side z.t := mask_eq.mpr no
  have seed := ((A.data side).trans e).trans (B.data side).symm
  have q := (carryPhase h diff.1 seed k pos le_rfl).2 rfl
  have a := E.past _ I
  have b := E.past _ J
  rw [←carryTurn h] at b
  unfold signal query at a b
  rw [q] at a
  exact diff.2 (Option.some.inj (a.symm.trans b))

def around (ρ : ℕ) (T : Tape) : Fin (2*ρ+1) → Bool :=
  fun x => T ((x.val:ℤ) - (ρ:ℤ))

lemma around_eq {ρ : ℕ} {T W : Tape} (e : around ρ T=around ρ W) (p : ℤ)
    (lo : -(ρ:ℤ)≤p) (hi : p≤(ρ:ℤ)) : T p=W p := by
  let k : Fin (2*ρ+1) := ⟨(p+ρ).toNat,by omega⟩
  have h := congrFun e k
  unfold around at h
  rwa [show (k.val:ℤ)-(ρ:ℤ)=p by dsimp [k];omega] at h
#print axioms sender
end CrossRay

-- BEGIN RayMemory
namespace CrossRay
open Sesame7Cuts Excursion Finset Motor HalfMemory TerminalRank
set_option autoImplicit false
set_option maxHeartbeats 4400000
variable {σ : Type} {M : Machine σ} {s f : σ} {x y z : Point σ}
  {l : Log σ} {i j d D ρ R : ℕ} {U : Bool → Point σ}

def Samples (M : Machine σ) (x : Point σ) (l : Log σ) (y : Point σ)
    (v : ℕ → Point σ) : Prop :=
  ∀ a, a < (word 0 l).length → Arrival M x l y a (v a) ∧
      (v a).q=atTime x.q (word 0 l) a ∧ (v a).h=gate 0 (turn (a+1))

def Chain {α : Type} (x : Point σ) (l : Log σ) (v : ℕ → Point σ)
    (ρ d : ℕ) (tag : ℕ → α) (S : Finset ℕ) : Prop :=
  let w := word 0 l
  let r := atTime x.q w
  (∀ a ∈ S, a+d<w.length) ∧ ∀ a ∈ S, ∀ b ∈ S, a<b →
    tag a=tag b ∧ (v a).q=(v b).q ∧ (v a).h=(v b).h ∧
    (∀ p : ℤ, -(ρ:ℤ)≤p → p≤ρ → (v a).t p=(v b).t p) ∧
    ∃ k, d<k ∧ b+k<w.length ∧ forks r a b k ∧
      ∃ p, On 0 (turn (a+k)) p ∧ (p < -(ρ:ℤ) ∨ (ρ:ℤ) < p) ∧ (v a).t p≠(v b).t p

theorem selected [Fintype σ] {α : Type} [Fintype α] (B : begins U x)
    (P : Path M x l y) (halt : cell M y=none) (h : collision (word 0 l) D)
    (cap : 2*need σ (α × (Fin (2*ρ+1) → Bool)) d R+d ≤ D) :
    ∃ v, Samples M x l y v ∧
      ∀ tag : ℕ → α, ∃ S : Finset ℕ, R<S.card ∧ Chain x l v ρ d tag S := by
  classical
  let w := word 0 l
  let r := atTime x.q w
  have exactWord : matchesRay (word 0 l) r := fun t h => (existing x.q _ h).symm
  have all (t : ℕ) : ∃ p, t<w.length → Arrival M x l y t p ∧
      p.q=r t ∧ p.h=gate 0 (turn (t+1)) ∧ ready M U r (t+1) p := by
    by_cases lt : t<w.length
    · obtain ⟨p,ok⟩ := arrival B P exactWord lt
      exact ⟨p,fun _ => ok⟩
    exact ⟨x,fun h => (lt h).elim⟩
  choose v e using all
  refine ⟨v,fun a h => ⟨(e _ h).1,(e _ h).2.1,(e _ h).2.2.1⟩,?_⟩
  intro tag
  obtain ⟨S,big,ok,split⟩ := fork_many h x.q cap (fun a => (tag a,around ρ (v a).t))
  refine ⟨S,big,ok,?_⟩
  intro a ha b hb lt
  have A := e a (lt_of_le_of_lt (Nat.le_add_right a d) (ok a ha))
  have C := e b (lt_of_le_of_lt (Nat.le_add_right b d) (ok b hb))
  obtain ⟨E,T,J,k,gt,live,V⟩ := split _ ha _ hb lt
  obtain ⟨tags,localEq⟩ := Prod.mk.inj E
  have t := sender (complete B P halt exactWord) T A.2.2.2 C.2.2.2
    (k:=k) (by omega) (by omega) live V
  obtain ⟨p,side,diff⟩ := t
  have q : (v a).q=(v b).q :=
    A.2.1.trans ((J 0 (Nat.zero_le _)).trans C.2.1.symm)
  have head : (v a).h=(v b).h := by rw [A.2.2.1,C.2.2.1,carryTurn T]
  exact ⟨tags,q,head,around_eq localEq,k,gt,live,V,p,side,
    by by_contra! near;exact diff (around_eq localEq p near.1 near.2),diff⟩

def Many (M : Machine σ) (s f : σ) (ρ d R : ℕ) (α : Type) :=
  ∃ (i j : ℕ) (l : Log σ) (y : Point σ),
    let x := tr (-(wall i:ℤ)) (input s (size (i+j)) 3)
    Path M x l y ∧ rel y=out f (total (i+j)) ∧ cell M y=none ∧
    ∃ v, Samples M x l y v ∧
      ∀ tag : ℕ → α, ∃ S : Finset ℕ, R<S.card ∧ Chain x l v ρ d tag S

theorem many [Fintype σ] [DecidableEq σ] (G : Rules M s f) (ρ d R : ℕ)
    (α : Type) [Fintype α] : Many M s f ρ d R α := by
  let D := 2*need σ (α × (Fin (2*ρ+1) → Bool)) d R+d
  obtain ⟨n,i,l,y,le,path,output,halt,h,-⟩ := unbounded G D
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le le
  let c := -(wall i:ℤ)
  have route := path.translate c
  have oh : rel (tr c y)=out f (total (i+j)) := (trRel _ _).trans output
  have H : cell M (tr c y)=none := noStep.mp (by rw [trRel];exact noStep.mpr halt)
  have cl : collision (word 0 (shift c l)) D := by
    have u := shift_word c (wall i) l
    rw [show (wall i:ℤ)+c=0 by unfold c;omega] at u
    rwa [u]
  exact ⟨i,j,_,_,route,oh,H,selected (initialParts s i j) route H cl le_rfl⟩

#print axioms selected
#print axioms many
end CrossRay


/- Universal necessary condition from the exact Goldbach 18-state task.
https://www.goldbach.tech/api/v1/tasks/L-goldbach-tm-goldbach18-behavior-challenge
All five behavioural requirements are included, even though bootstrap is not used. -/
theorem CrossRay.frozen : (
let Config := fun k : ℕ => Fin k × (ℤ → Bool)
let Move := fun k : ℕ => Bool × Bool × Fin k
let Row := fun k : ℕ => Option (Move k) × Option (Move k)
let Machine := fun k : ℕ => Fin k → Row k
let step := fun {k : ℕ} (M : Machine k) (c : Config k) =>
  let row := M c.1
  ((if c.2 0 then row.2 else row.1)).map fun (bit, right, q) =>
    let displacement : ℤ := if right then 1 else -1
    (q, fun i =>
      let j := i + displacement
      if j = 0 then bit else c.2 j)
let run := fun {k : ℕ} (M : Machine k) (c : Config k) (t : ℕ) =>
  Nat.rec (motive := fun _ => Option (Config k)) (some c)
    (fun _ previous => previous.bind (step M)) t
let blank := fun {k : ℕ} (start : Fin k) => (start, fun _ : ℤ => false)
let pair := fun {k : ℕ} (entry : Fin k) (p q : ℕ) =>
  (entry, fun i : ℤ => decide ((0 ≤ i ∧ i ≤ (p : ℤ)) ∨
    ((p : ℤ) + 2 ≤ i ∧ i ≤ (p : ℤ) + (q : ℤ) + 2)))
let output := fun {k : ℕ} (stop : Fin k) (n : ℕ) =>
  (stop, fun i : ℤ => decide (i = -1 ∨ (1 ≤ i ∧ i ≤ (n : ℤ))))
let reaches := fun {k : ℕ} (M : Machine k) (c d : Config k) =>
  ∃ t : ℕ, 0 < t ∧ run M c t = some d
let pairRules := fun {k : ℕ} (M : Machine k) (entry : Fin k) =>
  ∀ p q : ℕ, 2 ≤ p → 2 ≤ q →
    (Nat.Prime p ∧ Nat.Prime q → reaches M (pair entry p q) (pair entry (p + q) 2)) ∧
    (¬ (Nat.Prime p ∧ Nat.Prime q) → reaches M (pair entry p q) (pair entry (p - 1) (q + 1)))
∀ (M : Machine 18) (entry stop : Fin 18), (
  entry ≠ stop ∧
  reaches M (blank (0 : Fin 18)) (pair entry 2 2) ∧
  pairRules M entry ∧
  (∀ q : ℕ, 2 ≤ q → reaches M (pair entry 1 q) (output stop (q + 1))) ∧
  ∀ n : ℕ, step M (output stop n) = none) → (∀ d, CrossRay.Spec M entry stop d) ∧
      ∀ ρ d R : ℕ, ∀ α : Type, [Fintype α] → CrossRay.Many M entry stop ρ d R α) := by
  dsimp only
  intro M entry stop rules
  obtain ⟨ne,_boot,update,unit,halt⟩ := rules
  have G : Sesame7Cuts.Rules M entry stop := ⟨ne,update,unit,halt⟩
  exact ⟨CrossRay.unbounded G,fun ρ d R α _ => CrossRay.many G ρ d R α⟩
#print axioms CrossRay.frozen
