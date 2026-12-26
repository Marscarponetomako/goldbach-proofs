import Mathlib.Tactic.NormNum.Prime
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Fin
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Ring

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

namespace CrossRay
open Sesame7Cuts HalfMemory
variable {σ : Type} {M : Machine σ} {x y z : Point σ} {l t : Log σ}
lemma concatPath (H : Path M x l z) (J : Path M z t y) : Path M x (l++t) y := by
  induction H with
  | nil => exact J
  | more h _ ih => exact .more h (ih J)

end CrossRay

-- BEGIN EastRead
/- In a halting run with prime first argument, the first fresh zero
to the right of the whole argument has to be reached. -/
namespace East
open Sesame7Cuts Excursion HalfMemory CrossRay
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {σ : Type} {M : Machine σ} {s f e : σ} {x y z u v : Point σ}
    {l t : Log σ} {a b : ℤ} {p q : ℕ}

def Front (M : Machine σ) (x y : Point σ) (a : ℤ) :=
  ∃ u z r t, Path M x r u ∧ Jump M u z ∧ u.h+1=a ∧ z.h=a ∧ Path M z t y ∧
    ∀ i, a ≤ i → z.t i=x.t i

lemma forced (P : Path M x l y) (Q : Path M u t v)
    (halt : cell M y=none) (lt : x.h<a)
    (same : x.h=u.h) (state : x.q=u.q)
    (left : ∀ i, i < a → x.t i=u.t i)
    (failure : ¬ (∀ i, a ≤ i → u.t i=v.t i)) : Front M x y a := by
  induction P generalizing u t with
  | nil x =>
    cases Q with
    | nil => exact (failure (fun _ _ => rfl)).elim
    | more J _ =>
      have eq : cell M u=cell M x := by
        rw [cell,←state,←same,←left _ lt]
        rfl
      exact (done J (eq.trans halt)).elim
  | @more x z y l J P ih =>
    cases Q with
    | nil => exact (failure (fun _ _ => rfl)).elim
    | @more _ w _ m H T =>
      have adj := J.adj
      by_cases hi : a  ≤  z.h
      · exact ⟨x,z,[],l,.nil _,J,by omega,by omega,P,fun _ le => J.same (by omega)⟩
      have cellEq : cell M x=cell M u := by rw [cell,cell,left _ lt,same,state]
      have step : z.h=w.h ∧ z.q=w.q ∧ ∀ i, i < a → z.t i=w.t i := by
        obtain ⟨b,d,c,h,f⟩ := J
        obtain ⟨b',d',c',h',f'⟩ := H
        rw [cellEq,c'] at c
        obtain ⟨rfl,e⟩ := Prod.mk.inj (Option.some.inj c)
        obtain ⟨rfl,vv⟩ := Prod.mk.inj e
        exact ⟨by rw [h,h',same],vv.symm,fun i l => by rw [f,f',same,left _ l]⟩
      have fail : ¬ (∀ i, a ≤ i → w.t i=v.t i) := by
        intro g
        apply failure
        intro i le
        rw [←g _ le,H.same (by omega)]
      obtain ⟨r,z',h,g,N,U,E,A,V,k⟩ :=
        ih T halt (by omega) step.1 step.2.1 step.2.2 fail
      exact ⟨r,z',_,g,.more J N,U,E,A,V,fun i le => (k i le).trans (J.same (by omega))⟩

/-- The extra four terminal ones of the extended input cannot all survive
a successful double-prime step. The new pair ends with exactly three ones. -/
lemma test (G : Rules M s f) (hp : p.Prime) (hq : 2 ≤ q)
    (P : Path M (input s p q) l y) (halt : cell M y=none)
    (lo : 0<a) (hi : a ≤ (p:ℤ)+q+3) : Front M (input s p q) y a := by
  obtain ⟨w,hb,pr⟩ := Nat.exists_infinite_primes (q+4)
  obtain ⟨n,_,run⟩ := (G.update p w hp.two_le pr.two_le).1 ⟨hp,pr⟩
  obtain ⟨t,v,Q,_,eq⟩ := extract (x:=input s p w) (by simpa [input] using run)
  apply forced P Q halt lo rfl rfl
  · intro i h
    simp only [input,absAt,pair]
    rw [decide_eq_decide]
    omega
  intro E
  have useAt (i : ℤ) (ge : a ≤ i) :
      ((0 ≤ i ∧ i ≤ p) ∨ ((p:ℤ)+2 ≤ i ∧ i ≤ (p:ℤ)+w+2)) ↔
      ((0 ≤ i-v.h ∧ i-v.h ≤ (p:ℤ)+w) ∨
        ((p:ℤ)+w+2 ≤ i-v.h ∧ i-v.h ≤ (p:ℤ)+w+4)) := by
    have e := congrFun (congrArg (@Prod.snd σ Tape) eq) (i-v.h)
    simp only [rel,sub_add_cancel,pair] at e
    rw [←E _ ge] at e
    simp only [input,absAt,pair] at e
    rw [decide_eq_decide] at e
    omega
  have p1 := useAt ((p:ℤ)+w+2) (by omega)
  have p2 := useAt (v.h+p+w+4) (by omega)
  have p3 := useAt ((p:ℤ)+w-1) (by omega)
  omega

#print axioms test
end East

-- BEGIN EastEdge
namespace East
open Sesame7Cuts Excursion HalfMemory CrossRay
set_option autoImplicit false
set_option maxHeartbeats 3100000
variable {σ : Type} {M : Machine σ} {s f e : σ} {x y z u v : Point σ}
    {l t : Log σ} {a b : ℤ} {p q : ℕ}

def Solo (M : Machine σ) (e : σ) :=
  ∀ ⦃x y⦄, Jump M x y → x.h+1=y.h → y.q=e

lemma blankStop (P : Path M x l y) (E : Solo M e) (active : x.q=e)
    (zero : ∀ i, x.h ≤ i → x.t i=false) (halt : cell M y=none)
    (mark : y.t (y.h+1)=true) : ∃ w z, (M e).1=some (w,false,z) := by
  induction P with
  | nil => exact (Bool.noConfusion ((zero _ (by omega)).symm.trans mark))
  | @more x z y t J P ih =>
    have A := J
    obtain ⟨w,r,c,h,g⟩ := J
    simp [cell,active,zero _ le_rfl] at c
    cases r with
    | false => exact ⟨w,z.q,c⟩
    | true =>
      have hh : x.h+1=z.h := h.symm
      apply ih (E A hh) _ halt mark
      intro i ge
      rw [A.same (by omega),zero i (by omega)]

def Locked (e : σ) (a : ℤ) (x : Point σ) : Prop :=
  x.h ≤ a ∧ x.t a=false ∧ (x.h=a → x.q=e)

lemma lock (P : Path M x l y) (E : Solo M e)
    (fixed : ∃ z, (M e).1=some (false,false,z)) (L : Locked e a x) : Locked e a y := by
  induction P with
  | nil => exact L
  | @more x z y t J _ ih =>
    apply ih
    obtain ⟨lo,Z,R⟩ := L
    obtain ⟨q,h⟩ := fixed
    rcases lt_or_eq_of_le lo with A|A
    · have adj := J.adj
      exact ⟨by omega,(J.same (by omega)).trans Z,fun he => E J (by omega)⟩
    obtain ⟨w,b,P,X,T⟩ := J
    rw [cell,R A,A,Z,h] at P
    simp only [Bool.false_eq_true,↓reduceIte,Option.some.injEq,Prod.mk.injEq] at P
    rw [←P.2.1] at X
    simp only [Bool.false_eq_true,↓reduceIte] at X
    exact ⟨by omega,by rw [T,ite_eq_left A.symm,←P.1],by intro;exfalso;omega⟩

lemma mustPass (P : Path M x l y) (E : Solo M e)
    (never : ∀ ⦃u v⦄, Jump M u v → u.q=e → v.h=u.h-1)
    (start : x.h ≤ 0 ∨ (x.h=1 ∧ x.q=e)) : y.h ≤ 1 := by
  induction P with
  | nil => omega
  | @more x z y t J _ ih =>
    apply ih
    rcases start with h|⟨h,s⟩
    · have adj := J.adj
      by_cases lt : z.h ≤ 0
      · exact .inl lt
      exact .inr ⟨by omega,E J (by omega)⟩
    have := never J s
    exact .inl (by omega)

lemma remember (P : Path M x l y) (E : Solo M e)
    (paint : ∃ z, (M e).1=some (true,false,z))
    (go : ∃ w z, (M e).2=some (w,true,z))
    (H : (a ≤ x.h ∧ x.q=e) ∨ ∃ j, x.h < j ∧ a ≤ j ∧ x.t j=true) :
    a ≤ y.h ∨ ∃ j, a ≤ j ∧ y.t j=true := by
  induction P with
  | nil =>
    rcases H with h|⟨j,_,le,A⟩
    · exact .inl h.1
    exact .inr ⟨j,le,A⟩
  | @more x z y t J _ ih =>
    apply ih
    have adj := J.adj
    rcases H with ⟨lo,r⟩|⟨j,ge,hi,mem⟩
    · rcases adj with a|a
      · exact .inl ⟨by omega,E J a.symm⟩
      obtain ⟨v,L⟩ := paint
      obtain ⟨b,u,R⟩ := go
      obtain ⟨w,d,c,h,T⟩ := J
      refine .inr ⟨x.h,by omega,lo,?_⟩
      have left : d=false := by cases d <;>simp at h ⊢;omega
      rw [cell,r,L,R,left] at c
      split at c
      · simp at c
      have hw := (Prod.mk.inj (Option.some.inj c)).1
      rw [T,ite_eq_left rfl,←hw]
    by_cases eq : z.h=j
    · exact .inl ⟨by omega,E J (by omega)⟩
    exact .inr ⟨j,by omega,hi,(J.same (by omega)).trans mem⟩

theorem offsetAux (E : Solo M e) (hq : 2 ≤ q)
    (face : Front M (input s p q) y ((p:ℤ)+q+3))
    (finish : rel y=out f (p+q)) (halt : cell M y=none) : 3 ≤ y.h := by
  have Y (i : ℤ) : y.t i=true ↔ i=y.h-1 ∨ (y.h+1 ≤ i ∧ i ≤ y.h+((p+q:ℕ):ℤ)) := by
    have h := congrFun (congrArg (@Prod.snd σ Tape) finish) (i-y.h)
    simp only [rel,sub_add_cancel,out] at h
    rw [h,decide_eq_true_iff]
    omega
  let a : ℤ := (p:ℤ)+q+3
  obtain ⟨u,z,t,T,A,J,L,H,O,Z⟩ := face
  change u.h+1=a at L
  change z.h=a at H
  have S : z.q=e := E J (L.trans H.symm)
  have fresh : ∀ i, z.h ≤ i → z.t i=false := by
    intro i ge
    rw [Z i (by unfold a at H;omega)]
    simp only [input,absAt,pair]
    rw [decide_eq_false_iff_not]
    unfold a at H
    omega
  obtain ⟨w,v,h⟩ := blankStop O E S fresh halt ((Y _).mpr (by omega))
  have pass : ∃ b u, (M e).2=some (b,true,u) := by
    by_contra no
    have never : ∀ ⦃x y⦄, Jump M x y → x.q=e → y.h=x.h-1 := by
      rintro x y ⟨b,d,c,r,_⟩ eq
      cases d with
      | false => exact r
      | true =>
        rw [cell,eq,h] at c
        split at c
        · exact (no ⟨b,y.q,c⟩).elim
        simp at c
    have := mustPass A E never (.inl le_rfl)
    unfold a at L
    omega
  have paint : w=true := by
    by_contra! e'
    have h0 : w=false := Bool.eq_false_iff.mpr e'
    rw [h0] at h
    have L₀ : Locked e ((p:ℤ)+1) (input s p q) := by
      refine ⟨by change (0:ℤ)≤_;omega,?_,by change (0:ℤ)=_ → _;omega⟩
      simp only [input,absAt,pair]
      rw [decide_eq_false_iff_not]
      omega
    have := (lock A E ⟨v,h⟩ L₀).1
    unfold a at L
    omega
  rw [paint] at h
  rcases remember (a:=a) O E ⟨v,h⟩ pass (.inl ⟨H.ge,S⟩) with right|⟨j,r,b⟩
  · unfold a at right;omega
  have := (Y j).mp b
  unfold a at r
  omega

theorem offset (G : Rules M s f) (E : Solo M e) (hp : p.Prime) (hq : 2 ≤ q)
    (P : Path M (input s p q) l y) (finish : rel y=out f (p+q)) : 3 ≤ y.h := by
  have H : cell M y=none := noStep.mp (by rw [finish];exact G.halt _)
  exact offsetAux E hq (test G hp hq P H (by omega) le_rfl) finish H
#print axioms offset
end East

-- BEGIN EastMeet
namespace East
open Sesame7Cuts Excursion HalfMemory CrossRay
set_option autoImplicit false
set_option maxHeartbeats 3400000
variable {σ : Type} {M : Machine σ} {s f e : σ} {x y z u v : Point σ}
    {l t : Log σ} {a b : ℤ} {p q : ℕ}

theorem exit (E : Solo M e) (P : Leg M 0 true x y)
    (inH : x.h<0) (outH : 0 ≤ y.h) : y.q=e := by
  induction P with
  | endAt => omega
  | @go x z y X J P ih =>
    by_cases h : z.h<0
    · exact ih h outH
    have adjacent := J.adj
    cases P with
    | endAt => exact E J (by omega)
    | go Y _ _ => exact (h (by simpa [On] using Y)).elim

theorem send (E : Solo M e) (P : Path M x l y) (X : x.h<0)
    (Y : 0 ≤ y.h) (halt : cell M y=none) :
    ∃ u t, Path M u t y ∧ t.length < l.length ∧
      u.h=0 ∧ u.q=e ∧ mask 0 false u.t=mask 0 false x.t := by
  obtain ⟨u,t,L,T,_,endAt,span⟩ := Leg.split (a:=0) (b:=true) P halt
  have h : On 0 true x.h := by simpa [On] using X
  have k : ¬ On 0 true u.h := by
    intro yes
    have v := endAt yes
    rw [v] at yes
    simp [On] at yes
    omega
  have H : 0 ≤ u.h := by simpa [On] using k
  exact ⟨_,_,T,span h k,exitHead L h k,exit E L X H,L.other⟩

theorem output (E : Solo M e) (P : Path M x l y) (Q : Path M u t v)
    (X : x.h<0) (U : u.h<0) (Y : 0 ≤ y.h) (V : 0 ≤ v.h)
    (halt : cell M y=none) (halt' : cell M v=none)
    (same : mask 0 false x.t=mask 0 false u.t) : room false y=room false v := by
  generalize len : l.length=n
  induction n using Nat.strong_induction_on generalizing x u l t with
  | ind n ih =>
    obtain ⟨p,r,A,short,h,f,e₁⟩ := send E P X Y halt
    obtain ⟨q,w,B,_,g,k,e₂⟩ := send E Q U V halt'
    have eq : room false p=room false q := by
      simp only [room,h,g,f,k,e₁,e₂,same]
    obtain ⟨p',r',L,W,H,D,_⟩ := Leg.split (a:=0) (b:=false) A halt
    obtain ⟨q',w',T,K,_,D',_⟩ := Leg.split (a:=0) (b:=false) B halt'
    have out : room false p'=room false q' :=
      ((correct L).symm.trans (congrArg (answer M false) eq)).trans (correct T)
    have sameH := congrArg Point.h out
    change p'.h=q'.h at sameH
    by_cases Z : p'.h<0
    · have S : mask 0 false p'.t=mask 0 false q'.t :=
        congrArg (fun a : Point σ => a.t) out
      exact ih r'.length (by omega) W K Z (by omega) S rfl
    rw [D (by simp [On];omega),D' (by simp [On];omega)] at out
    exact out

#print axioms output
end East

-- BEGIN EastLocal
namespace East
open Sesame7Cuts Excursion HalfMemory CrossRay TerminalRank
set_option autoImplicit false
set_option maxHeartbeats 3400000
variable {σ : Type} {M : Machine σ} {s f e : σ} {x y z u v : Point σ}
    {l t : Log σ} {a b : ℤ} {p q : ℕ}

def Lands (M : Machine σ) (x : Point σ) (e : σ) :=
  ∃ u z l, Path M x l u ∧ Jump M u z ∧ u.h+1=z.h ∧ z.q=e

def sameCode (M : Machine σ) (x : Point σ) (e : σ) :=
  ∀ a, Lands M x a → a=e

def reroute (e : σ) (m : Bool × Bool × σ) : Bool × Bool × σ :=
  (m.1,m.2.1,if m.2.1 then e else m.2.2)

def pin (M : Machine σ) (e : σ) : Machine σ := fun s =>
  ((M s).1.map (reroute e),(M s).2.map (reroute e))

lemma pinned (M : Machine σ) (e : σ) :
    cell (pin M e) x=(cell M x).map (reroute e) := by
  unfold cell pin
  split <;>rfl

lemma single (M : Machine σ) (e : σ) : Solo (pin M e) e := by
  rintro x y ⟨w,d,H,A,_⟩ J
  have yes : d=true := by cases d <;>simp at A ⊢;omega
  rw [pinned,yes] at H
  cases h : cell M x with
  | none => simp [h] at H
  | some v =>
    simp only [h,Option.map_some,reroute,Option.some.injEq,Prod.mk.injEq] at H
    rw [←H.2.2,H.2.1];rfl

lemma keeps (A : sameCode M x e) (H : Path M x t u) (J : Jump M u v) :
    Jump (pin M e) u v := by
  have answer : u.h+1=v.h → v.q=e :=
    fun C => A _ ⟨_,_,_,H,J,C,rfl⟩
  obtain ⟨w,b,C,L,S⟩ := J
  refine ⟨w,b,?_,L,S⟩
  rw [pinned,C,Option.map_some]
  cases b with
  | false => rfl
  | true => simp [reroute,answer L.symm]

lemma saved (A : sameCode M x e) (H : Path M x t u) (P : Path M u l v) :
    Path (pin M e) u l v := by
  induction P generalizing t with
  | nil => exact .nil _
  | more J _ ih =>
    exact .more (keeps A H J) (ih (concatPath H (.more J (.nil _))))

lemma kept (A : sameCode M x e) (P : Front M x y a) :
    Front (pin M e) x y a := by
  obtain ⟨u,z,t,r,T,J,L,S,H,F⟩ := P
  exact ⟨u,z,t,r,saved A (.nil _) T,keeps A T J,L,S,
    saved A (concatPath T (.more J (.nil _))) H,F⟩

lemma play (G : Rules M s f) (hp : p.Prime) (hq : 2 ≤ q)
    (endAt : R M (pair s p q) (out f (p+q))) (A : sameCode M (input s p q) e)
    (a : ℤ) (small : a ≤ 3) :
    ∃ y l, Path (pin M e) (tr (-a) (input s p q)) l y ∧
      rel y=out f (p+q) ∧ 0 ≤ y.h ∧ cell (pin M e) y=none := by
  obtain ⟨n,h⟩ := endAt
  obtain ⟨l,y,P,_,H⟩ := extract (x:=input s p q) (by simpa [input] using h)
  have stop : cell M y=none := noStep.mp (by rw [H];exact G.halt _)
  have stop' : cell (pin M e) y=none := by rw [pinned,stop];rfl
  have w := kept A (test (a:=(p:ℤ)+q+3) G hp hq P stop (by omega) le_rfl)
  have hi := offsetAux (single M e) hq w H stop'
  refine ⟨_,_,(saved A (.nil _) P).translate (-a),(trRel _ _).trans H,?_,?_⟩
  · change 0 ≤ y.h + -a
    omega
  exact noStep.mp (by rw [trRel];exact noStep.mpr stop')

lemma realTail (finish : rel y=out f p) (i : ℤ) :
    y.t i=true ↔ i=y.h-1 ∨ (y.h+1 ≤ i ∧ i ≤ y.h+(p:ℤ)) := by
  have h := congrFun (congrArg (@Prod.snd σ Tape) finish) (i-y.h)
  simp only [rel,sub_add_cancel,out] at h
  rw [h,decide_eq_true_iff]
  omega

theorem leanRight (G : Rules M s f)
    (E₁ : R M (pair s 2 q) (out f (2+q))) (E₂ : R M (pair s 3 q) (out f (3+q)))
    (hq : 2 ≤ q)
    (A : sameCode M (input s 2 q) e) (B : sameCode M (input s 3 q) e) : False := by
  obtain ⟨u,l,P,U,H,W⟩ := play G (by decide) hq E₁ A 1 (by decide)
  obtain ⟨v,t,Q,V,K,Z⟩ := play G (by decide) hq E₂ B 2 (by decide)
  have eq : room false u=room false v := by
    refine output (single M e) P Q (by exact (by decide : (0:ℤ)+ -1<0))
      (by exact (by decide : (0:ℤ)+ -2<0)) H K W Z ?_
    apply mask_eq.mpr
    intro i o
    simp [On] at o
    simp only [tr,input,absAt,pair]
    rw [decide_eq_decide]
    omega
  have h := congrArg Point.h eq
  change u.h=v.h at h
  have b := congrArg Point.t eq
  change mask 0 false u.t=mask 0 false v.t at b
  let i := v.h+((3+q:ℕ):ℤ)
  have C : On 0 false i := by simp [On,i];omega
  have Y := (realTail V i).mpr (by unfold i;omega)
  rw [←mask_eq.mp b i C] at Y
  have m := (realTail U i).mp Y
  unfold i at m
  omega

#print axioms leanRight
end East

-- BEGIN EastTwo
namespace East
open Sesame7Cuts Excursion HalfMemory CrossRay TerminalRank
set_option autoImplicit false
set_option maxHeartbeats 3400000
variable {σ : Type} {M : Machine σ} {s f e : σ} {x y z u v : Point σ}
    {l t : Log σ} {a b : ℤ} {p q : ℕ}

lemma earlier (J : Jump M x y) (L : Lands M y e) : Lands M x e := by
  obtain ⟨u,z,t,P,A,B,H⟩ := L
  exact ⟨u,z,_,.more J P,A,B,H⟩

lemma shared (P : Path M x l y) (Q : Path M u t v) (Y : 0<y.h) (V : 0<v.h)
    (X : x.h ≤ 0) (same : x.h=u.h) (state : x.q=u.q)
    (left : ∀ i, i ≤ 0 → x.t i=u.t i) :
    ∃ a, Lands M x a ∧ Lands M u a := by
  induction P generalizing u t with
  | nil => omega
  | @more x z y l J _ ih =>
    cases Q with
    | nil => omega
    | @more _ w _ m H T =>
      have cellEq : cell M x=cell M u := by rw [cell,cell,left _ X,same,state]
      have step : z.h=w.h ∧ z.q=w.q ∧ ∀ i, i ≤ 0 → z.t i=w.t i := by
        obtain ⟨b,d,c,h,f⟩ := J
        obtain ⟨b',d',c',h',f'⟩ := H
        rw [cellEq,c'] at c
        obtain ⟨rfl,e⟩ := Prod.mk.inj (Option.some.inj c)
        obtain ⟨rfl,D⟩ := Prod.mk.inj e
        exact ⟨by rw [h,h',same],D.symm,fun i l => by rw [f,f',same,left _ l]⟩
      have adj := J.adj
      by_cases hi : z.h > 0
      · exact ⟨z.q,⟨x,z,[],.nil _,J,by omega,rfl⟩,
          ⟨u,w,[],.nil _,H,by omega,step.2.1.symm⟩⟩
      obtain ⟨a,A,B⟩ := ih T Y (by omega) step.1 step.2.1 step.2.2
      exact ⟨a,earlier J A,earlier H B⟩

lemma advances (G : Rules M s f) (hp : p.Prime) (hq : 2 ≤ q)
    (endAt : R M (pair s p q) (out f (p+q))) :
    ∃ u l, Path M (input s p q) l u ∧ 0<u.h := by
  obtain ⟨n,h⟩ := endAt
  obtain ⟨l,y,P,_,H⟩ := extract (x:=input s p q) (by simpa [input] using h)
  have stop : cell M y=none := noStep.mp (by rw [H];exact G.halt _)
  obtain ⟨u,z,t,k,A,_,L,_⟩ := test (a:=(p:ℤ)+q+3) G hp hq P stop (by omega) le_rfl
  exact ⟨u,t,A,by omega⟩

def Split (M : Machine σ) (x : Point σ) :=
  ∃ a b, a≠b ∧ Lands M x a ∧ Lands M x b

theorem two (G : Rules M s f) (hq : 2 ≤ q) (bad : ¬q.Prime) (next : ¬(q+1).Prime) :
    Split M (input s 2 q) ∨ Split M (input s 3 q) := by
  have A : R M (pair s 2 q) (out f (2+q)) := by
    have t := (G.update 2 q le_rfl hq).2 (fun p => bad p.2)
    rw [show 2+q=q+1+1 by omega]
    exact t.r.trans (G.unit _ (by omega)).r
  have B : R M (pair s 3 q) (out f (3+q)) := by
    have t := (G.update 3 q (by decide) hq).2 (fun p => bad p.2)
    have u := (G.update 2 (q+1) le_rfl (by omega)).2 (fun p => next p.2)
    rw [show 3+q=q+1+1+1 by omega]
    exact (t.r.trans u.r).trans (G.unit _ (by omega)).r
  obtain ⟨p,l,P,Y⟩ := advances G (by decide) hq A
  obtain ⟨r,t,Q,V⟩ := advances G (by decide) hq B
  have left : ∀ i, i ≤ (0:ℤ) → (input s 2 q).t i=(input s 3 q).t i := by
    intro i le
    simp only [input,absAt,pair]
    rw [decide_eq_decide]
    omega
  obtain ⟨e,H,K⟩ := shared P Q Y V le_rfl rfl rfl left
  by_contra! no
  apply leanRight (e:=e) G A B hq
  · exact fun x h => Classical.byContradiction (fun ne => no.1 ⟨x,e,ne,h,H⟩)
  exact fun x h => Classical.byContradiction (fun ne => no.2 ⟨x,e,ne,h,K⟩)

theorem eight (G : Rules M s f) :
    Split M (input s 2 8) ∨ Split M (input s 3 8) :=
  two G (by decide) (by decide) (by decide)
#print axioms two
#print axioms eight
end East


/- Universal necessary condition from the exact Goldbach 18-state task.
https://www.goldbach.tech/api/v1/tasks/L-goldbach-tm-goldbach18-behavior-challenge
All five behavioural requirements are included, even though bootstrap is not used. -/
theorem East.frozen : (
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
  ∀ n : ℕ, step M (output stop n) = none) → ∀ q : ℕ, 2 ≤ q → ¬q.Prime → ¬(q+1).Prime →
      East.Split M (Excursion.input entry 2 q) ∨ East.Split M (Excursion.input entry 3 q)) := by
  dsimp only
  intro M entry stop rules
  obtain ⟨ne,_boot,update,unit,halt⟩ := rules
  have G : Sesame7Cuts.Rules M entry stop := ⟨ne,update,unit,halt⟩
  exact fun _ => East.two G
#print axioms East.frozen
