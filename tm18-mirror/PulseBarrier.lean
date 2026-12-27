/-
Copyright (c) 2026 Marscarponetomako. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
A necessary two-step separation test for Goldbach machines.
Semantics as in L-goldbach-tm-goldbach18-behavior-challenge. The
two finite computations use every specified cell, and no unspecified
cell. In a partial table none means a wildcard. In the step function
of a completed machine it means no transition.

This is a necessary condition only. The algorithms here are
single-hole mirror trial-division variants. No assumption of first arrival.
State A is zero, state O the pair entry, P the composite exit.
-/
namespace MirrorPulse
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
abbrev Config (k : ℕ) := Fin k × (ℤ → Bool)
abbrev Move (k : ℕ) := Bool × Bool × Fin k
abbrev Row (k : ℕ) := Option (Move k) × Option (Move k)
abbrev Machine (k : ℕ) := Fin k → Row k

variable {k : ℕ}

def step (M : Machine k) (c : Config k) : Option (Config k) :=
  let row := M c.1
  ((if c.2 0 then row.2 else row.1)).map fun (bit, right, q) =>
    let displacement : ℤ := if right then 1 else -1
    (q, fun i =>
      let j := i + displacement
      if j = 0 then bit else c.2 j)

def run (M : Machine k) (c : Config k) (t : ℕ) : Option (Config k) :=
  Nat.rec (motive := fun _ => Option (Config k)) (some c)
    (fun _ previous => previous.bind (step M)) t

def blank (start : Fin k) : Config k := (start, fun _ => false)

def pair (entry : Fin k) (p q : ℕ) : Config k :=
  (entry, fun i : ℤ => decide ((0 ≤ i ∧ i ≤ (p : ℤ)) ∨
    ((p : ℤ) + 2 ≤ i ∧ i ≤ (p : ℤ) + (q : ℤ) + 2)))

def output (stop : Fin k) (n : ℕ) : Config k :=
  (stop, fun i : ℤ => decide (i = -1 ∨ (1 ≤ i ∧ i ≤ (n : ℤ))))

def reaches (M : Machine k) (c d : Config k) : Prop :=
  ∃ t : ℕ, 0 < t ∧ run M c t = some d

def pairRules (M : Machine k) (entry : Fin k) : Prop :=
  ∀ p q : ℕ, 2 ≤ p → 2 ≤ q →
    (Nat.Prime p ∧ Nat.Prime q → reaches M (pair entry p q) (pair entry (p + q) 2)) ∧
    (¬ (Nat.Prime p ∧ Nat.Prime q) → reaches M (pair entry p q) (pair entry (p - 1) (q + 1)))

/-- Only the three behavioral laws are needed. In particular startup is irrelevant. -/
structure Laws (M : Machine k) (entry stop : Fin k) : Prop where
  rules : pairRules M entry
  boundary : ∀ q : ℕ, 2 ≤ q → reaches M (pair entry 1 q) (output stop (q + 1))
  halt : ∀ n : ℕ, step M (output stop n) = none

variable {M : Machine k} {e z : Fin k} {c d f : Config k} {p q r a b : ℕ}

theorem run_add (M : Machine k) (c : Config k) (a b : ℕ) :
    run M c (a + b) = (run M c a).bind (fun x => run M x b) := by
  induction b with
  | zero =>
    change run M c a = (run M c a).bind (fun x => some x)
    cases run M c a <;> rfl
  | succ b ih =>
    change (run M c (a + b)).bind (step M) =
      (run M c a).bind (fun x => (run M x b).bind (step M))
    rw [ih]
    cases run M c a <;> rfl

theorem reaches.trans (h : reaches M c d) (g : reaches M d f) : reaches M c f := by
  obtain ⟨a, ha, had⟩ := h
  obtain ⟨b, _, hbf⟩ := g
  refine ⟨a + b, by omega, ?_⟩
  rw [run_add, had]
  exact hbf

theorem run_tail (hd : run M c a = some d) (hf : run M c b = some f) (h : a ≤ b) :
    run M d (b - a) = some f := by
  rw [← Nat.add_sub_of_le h, run_add, hd] at hf
  exact hf

theorem before_halt (hd : run M c a = some d) (hf : run M c b = some f)
    (ht : step M f = none) : a ≤ b := by
  by_contra! lt
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (show b + 1 ≤ a from lt)
  have hn : run M c (b + 1) = none := by
    change (run M c b).bind (step M) = none
    rw [hf]
    exact ht
  rw [run_add, hn] at hd
  contradiction

theorem no_return_if_halts (hd : run M c a = some d) (ht : step M d = none) :
    ¬ reaches M c c := by
  rintro ⟨b, hb, h⟩
  have hd' : run M c (b + a) = some d := by rw [run_add, h]; exact hd
  have := before_halt hd' hd ht
  omega

theorem Laws.two_output (S : Laws M e z) (hq : 2 ≤ q) (nq : ¬ Nat.Prime q) :
    reaches M (pair e 2 q) (output z (q + 2)) :=
  ((S.rules 2 q le_rfl hq).2 (fun g => nq g.2)).trans (S.boundary (q + 1) (by omega))

/-- If the orbit from c must pass through d and then halt,
two equal subsequent steps in the wrong temporal order are impossible. -/
theorem ordered_steps {x y z' : Config k}
    (cd : reaches M c d) (dz : reaches M d z') (hz : step M z' = none)
    (cx : run M c a = some x) (dy : run M d b = some y) (le : a ≤ b) :
    step M x ≠ step M y := by
  intro eq
  obtain ⟨t, ht, hcd⟩ := cd
  obtain ⟨n, _, hdz⟩ := dz
  have cy : run M c (t + b) = some y := by rw [run_add, hcd]; exact dy
  have cz : run M c (t + n) = some z' := by rw [run_add, hcd]; exact hdz
  cases hs : step M x with
  | none =>
    have no : run M c (a+1) = none := by
      change (run M c a).bind _ = none
      rw [cx]; exact hs
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show a+1 ≤ t+b by omega)
    rw [hm, run_add, no] at cy
    contradiction
  | some v =>
    have cv : run M c (a+1) = some v := by
      change (run M c a).bind _ = some v
      rw [cx]; exact hs
    have cv' : run M c (t+b+1) = some v := by
      change (run M c (t+b)).bind _ = some v
      rw [cy]; exact eq.symm.trans hs
    exact no_return_if_halts (run_tail cv cz (before_halt cv cz hz)) hz
      ⟨t+b+1-(a+1), by omega, run_tail cv cv' (by omega)⟩

theorem Laws.separate (S : Laws M e z)
    (x : run M (pair e 2 7) a = some c)
    (y : run M (pair e 2 9) b = some d) (lt : a ≤ b) :
    step M c ≠ step M d := by
  have order : reaches M (pair e 2 7) (pair e 2 9) := by
    have h2 : reaches M (pair e 2 7) (pair e 9 2) :=
      (S.rules 2 7 (by decide) (by decide)).1 (by decide)
    have h9 : reaches M (pair e 9 2) (pair e 8 3) :=
      (S.rules 9 2 (by decide) (by decide)).2 (by decide)
    have h8 : reaches M (pair e 8 3) (pair e 7 4) :=
      (S.rules 8 3 (by decide) (by decide)).2 (by decide)
    have h7 : reaches M (pair e 7 4) (pair e 6 5) :=
      (S.rules 7 4 (by decide) (by decide)).2 (by decide)
    have h6 : reaches M (pair e 6 5) (pair e 5 6) :=
      (S.rules 6 5 (by decide) (by decide)).2 (by decide)
    have h5 : reaches M (pair e 5 6) (pair e 4 7) :=
      (S.rules 5 6 (by decide) (by decide)).2 (by decide)
    have h4 : reaches M (pair e 4 7) (pair e 3 8) :=
      (S.rules 4 7 (by decide) (by decide)).2 (by decide)
    have h3 : reaches M (pair e 3 8) (pair e 2 9) :=
      (S.rules 3 8 (by decide) (by decide)).2 (by decide)
    exact h2.trans (h9.trans (h8.trans (h7.trans (h6.trans (h5.trans (h4.trans h3))))))
  exact ordered_steps order (S.two_output (by decide) (by decide)) (S.halt _) x y lt

/-- Row order A to R. For each row the zero action comes first. -/
def mirror0 : Machine 18 := ![
   (some (false, true, 10), some (true, true, 0)),
   (some (false, false, 12), some (false, true, 1)),
   (none, some (false, true, 1)),
   (none, none),
   (none, none),
   (some (true, false, 12), some (false, true, 5)),
   (some (true, false, 6), some (false, false, 7)),
   (some (true, false, 8), some (true, false, 7)),
   (some (false, true, 0), some (false, true, 11)),
   (none, none),
   (some (true, true, 15), some (true, true, 13)),
   (some (true, true, 5), some (true, true, 11)),
   (some (false, false, 6), some (true, true, 2)),
   (some (false, true, 1), some (false, true, 13)),
   (none, some (false, true, 12)),
   (some (false, true, 14), none),
   (none, none),
   (none, none)]
def mirror1 : Machine 18 := ![
   (some (true, true, 0), some (false, true, 10)),
   (some (false, false, 12), some (false, true, 1)),
   (none, some (false, true, 1)),
   (none, none),
   (none, none),
   (some (true, false, 12), some (false, true, 5)),
   (some (true, false, 6), some (true, false, 7)),
   (some (false, false, 8), some (false, false, 7)),
   (some (false, true, 0), some (false, true, 11)),
   (none, none),
   (some (true, true, 15), some (true, true, 13)),
   (some (true, true, 11), some (true, true, 5)),
   (some (false, false, 6), some (true, true, 2)),
   (some (false, true, 1), some (false, true, 13)),
   (none, some (false, true, 12)),
   (some (false, true, 14), none),
   (none, none),
   (none, none)]
def mirror2 : Machine 18 := ![
   (some (false, true, 10), some (true, true, 0)),
   (some (false, false, 12), some (false, true, 1)),
   (none, some (false, true, 1)),
   (none, none),
   (none, none),
   (some (false, true, 5), some (true, false, 12)),
   (some (false, false, 6), some (false, false, 7)),
   (some (true, false, 8), some (true, false, 7)),
   (some (false, true, 0), some (false, true, 11)),
   (none, none),
   (some (true, true, 13), some (true, true, 15)),
   (some (true, true, 5), some (true, true, 11)),
   (some (true, false, 6), some (true, true, 2)),
   (some (false, true, 13), some (false, true, 1)),
   (none, some (false, true, 12)),
   (some (false, true, 14), none),
   (none, none),
   (none, none)]
def mirror3 : Machine 18 := ![
   (some (true, true, 0), some (false, true, 10)),
   (some (false, false, 12), some (false, true, 1)),
   (none, some (false, true, 1)),
   (none, none),
   (none, none),
   (some (false, true, 5), some (true, false, 12)),
   (some (false, false, 6), some (true, false, 7)),
   (some (false, false, 8), some (false, false, 7)),
   (some (false, true, 0), some (false, true, 11)),
   (none, none),
   (some (true, true, 13), some (true, true, 15)),
   (some (true, true, 11), some (true, true, 5)),
   (some (true, false, 6), some (true, true, 2)),
   (some (false, true, 13), some (false, true, 1)),
   (none, some (false, true, 12)),
   (some (false, true, 14), none),
   (none, none),
   (none, none)]

def candidate (i : Fin 4) : Machine 18 := ![mirror0, mirror1, mirror2, mirror3] i
def entry : Fin 18 := 14
def port : Fin 18 := 15
def instr (T : Machine 18) (s : Fin 18) (b : Bool) : Option (Move 18) :=
  if b then (T s).2 else (T s).1

def ExtendsTable (V T : Machine 18) : Prop :=
  ∀ s b m, instr V s b = some m → instr T s b = some m

def Agrees (i : Fin 4) (T : Machine 18) : Prop :=
  ExtendsTable (candidate i) T

/-- Both lists have their nearest bit first. Any missing bits are zero. -/
structure Tape where
  s : Fin 18
  left : List Bool
  here : Bool
  right : List Bool
  deriving DecidableEq

def view (x : Tape) : Config 18 :=
  (x.s, fun i => match i with
  | .ofNat 0 => x.here
  | .ofNat (j+1) => x.right[j]?.getD false
  | .negSucc j => x.left[j]?.getD false)

def moveTape (x : Tape) (m : Move 18) : Tape :=
  if m.2.1 then
    ⟨m.2.2, m.1 :: x.left, x.right[0]?.getD false, x.right.tail⟩
  else
    ⟨m.2.2, x.left.tail, x.left[0]?.getD false, m.1 :: x.right⟩

def restricted (V : Machine 18) (x : Tape) : Option Tape :=
  (instr V x.s x.here).map (moveTape x)

def iterate (V : Machine 18) (x : Tape) (n : ℕ) : Option Tape :=
  Nat.rec (motive := fun _ => Option Tape) (some x)
    (fun _ prev => prev.bind (restricted V)) n

theorem moveTape_view (x : Tape) (m : Move 18) :
    view (moveTape x m) =
    (m.2.2, fun i : ℤ =>
      let j := i + (if m.2.1 then (1 : ℤ) else -1)
      if j = 0 then m.1 else (view x).2 j) := by
  obtain ⟨bit,dir,s⟩ := m
  cases dir <;> apply Prod.ext
  · rfl
  · funext i
    cases i with
    | ofNat j =>
      cases j with
      | zero => rfl
      | succ j =>
        have eq : (Int.ofNat (j + 1)) + (-1) = Int.ofNat j := by
          change ((j+1 : ℕ) : ℤ) + (-1) = (j : ℤ)
          omega
        change (bit :: x.right)[j]?.getD false =
          (if Int.ofNat (j+1) + (-1) = 0 then bit else (view x).2 (Int.ofNat (j+1) + (-1)))
        rw [eq]
        cases j with
        | zero => rfl
        | succ j =>
          have ne : Int.ofNat (j+1) ≠ 0 := by
            change ((j+1 : ℕ) : ℤ) ≠ 0
            omega
          rw [ite_eq_right ne, List.getElem?_cons_succ]
          rfl
    | negSucc j =>
      have eq : Int.negSucc j + (-1) = Int.negSucc (j+1) := by omega
      simp [view, moveTape, eq, List.getElem?_tail]
  · rfl
  · funext i
    cases i with
    | ofNat j =>
      change _ = (if Int.ofNat (j+1) = 0 then bit else (view x).2 (Int.ofNat (j+1)))
      have ne : Int.ofNat (j+1) ≠ 0 := by
        change ((j+1 : ℕ) : ℤ) ≠ 0
        omega
      rw [ite_eq_right ne]
      cases j with
      | zero => rfl
      | succ j =>
        change x.right.tail[j]?.getD false = x.right[j+1]?.getD false
        rw [List.getElem?_tail]
    | negSucc j =>
      cases j with
      | zero => rfl
      | succ j =>
        have eq : Int.negSucc (j+1) + 1 = Int.negSucc j := by omega
        simp [view, moveTape, eq]

theorem restricted_sound {V T : Machine 18} (hT : ExtendsTable V T) {x y : Tape}
    (h : restricted V x = some y) : step T (view x) = some (view y) := by
  obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
  unfold step
  change (instr T x.s x.here).map _ = _
  rw [hT _ _ _ hm]
  exact congrArg some (moveTape_view x m).symm

theorem iterate_sound {V T : Machine 18} (hT : ExtendsTable V T) {x y : Tape} {n : ℕ}
    (h : iterate V x n = some y) : run T (view x) n = some (view y) := by
  induction n generalizing y with
  | zero =>
    change some x = some y at h
    cases h
    rfl
  | succ n ih =>
    change (iterate V x n).bind (restricted V) = some y at h
    change (run T (view x) n).bind (step T) = some (view y)
    cases hx : iterate V x n with
    | none => rw [hx] at h; contradiction
    | some x' =>
      rw [hx] at h
      rw [ih hx]
      exact restricted_sound hT h

theorem bounded_pair (x : Tape) (p q : ℕ)
    (state : x.s = entry) (hl : x.left.length ≤ 14) (hr : x.right.length ≤ 14)
    (bound : p + q + 2 ≤ 14)
    (test : ∀ i : Fin 29, (view x).2 ((i.val : ℤ) - 14) =
      (pair entry p q).2 ((i.val : ℤ) - 14)) :
    view x = pair entry p q := by
  apply Prod.ext
  · exact state
  funext i
  by_cases small : -14 ≤ i ∧ i ≤ 14
  · let j : Fin 29 := ⟨(i + 14).toNat, by omega⟩
    have eq : (j.val : ℤ) - 14 = i := by unfold j; simp; omega
    have g := test j
    rw [eq] at g
    exact g
  have off : (pair entry p q).2 i = false := by
    apply decide_eq_false
    omega
  rw [off]
  cases i with
  | ofNat j =>
    cases j with
    | zero => exact (small (by decide)).elim
    | succ j =>
      change ¬(-14 ≤ ((j+1 : ℕ) : ℤ) ∧ ((j+1 : ℕ) : ℤ) ≤ 14) at small
      change x.right[j]?.getD false = false
      rw [List.getElem?_eq_none (by omega : x.right.length ≤ j)]
      rfl
  | negSucc j =>
    change x.left[j]?.getD false = false
    rw [List.getElem?_eq_none (by omega : x.left.length ≤ j)]
    rfl

def x7 : Tape := ⟨entry, [], true, [true,true,false,true,true,true,true,true,true,true,true]⟩
def x9 : Tape := ⟨entry, [], true, [true,true,false,true,true,true,true,true,true,true,true,true,true]⟩
def left : List Bool := [true,false,true,true,true,true,true,true,false,true,false,true,false]
def cut7 : Tape := ⟨entry, false::left, false, []⟩
def cut9 : Tape := ⟨port, left, true, [true,false]⟩

theorem traces : ∀ i : Fin 4, iterate (candidate i) x7 327 = some cut7 ∧
    iterate (candidate i) x9 372 = some cut9 := by decide +kernel

theorem pair7 : view x7 = pair entry 2 7 := by
  apply bounded_pair <;> decide +kernel
theorem pair9 : view x9 = pair entry 2 9 := by
  apply bounded_pair <;> decide +kernel

/-- Conditional local obstruction, uniform in the unspecified cells and stop state. -/
theorem forbid_common_action {i : Fin 4} {T : Machine 18} {z' u : Fin 18}
    (S : Laws T entry z') (hT : Agrees i T)
    (turn : (T entry).1 = some (true, false, u)) :
    (T u).1 ≠ (T port).2 := by
  have h7 := iterate_sound (show ExtendsTable (candidate i) T from hT) (traces i).1
  have h9 := iterate_sound (show ExtendsTable (candidate i) T from hT) (traces i).2
  rw [pair7] at h7
  rw [pair9] at h9
  have h8 : run T (pair entry 2 7) (327+1) = some (view (moveTape cut7 (true,false,u))) := by
    change (run T (pair entry 2 7) 327).bind _ = _
    rw [h7]
    change step T (view cut7) = _
    unfold step
    change (T entry).1.map _ = _
    rw [turn]
    exact congrArg some (moveTape_view cut7 (true,false,u)).symm
  have back : view (moveTape cut7 (true,false,u)) = view ⟨u,left,false,[true,false]⟩ := by
    apply Prod.ext
    · rfl
    funext j
    cases j with
    | ofNat n =>
      cases n with
      | zero => rfl
      | succ n => cases n with
        | zero => rfl
        | succ n => cases n <;> rfl
    | negSucc n => rfl
  rw [back] at h8
  intro heq
  apply S.separate h8 h9 (by decide)
  unfold step
  change (T u).1.map _ = (T port).2.map _
  rw [heq]
  cases (T port).2 with
  | none => rfl
  | some m =>
    simp only [Option.map_some, Option.some.injEq]
    apply Prod.ext
    · rfl
    funext j
    by_cases fj : j + (if m.2.1 then (1 : ℤ) else -1) = 0
    · simp [fj]
    · simp only [ite_eq_right fj]
      generalize j + (if m.2.1 then (1 : ℤ) else -1) = l at *
      cases l with
      | ofNat n => cases n with
        | zero => exact (fj rfl).elim
        | succ n => rfl
      | negSucc n => rfl

#print axioms MirrorPulse.ordered_steps
#print axioms MirrorPulse.traces
#print axioms MirrorPulse.forbid_common_action
end MirrorPulse
