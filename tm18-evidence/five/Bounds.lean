import Mathlib.Computability.TuringMachine.Tape
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic.NormNum.Prime
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.IntervalCases
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.NumberTheory.Primorial
import Mathlib.Data.Nat.GCD.BigOperators

-- ===== Upper19 =====
/- 19-state upper bound by SESZFY, 20 December 2026, Apache-2.0.
https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/9250#discussioncomment-20562665
Upstream sha256 1f8d8e78807a6407e124fdae35dfeac78fa7da86435964a7bc4b385e589ca21f
Prime kernel adapted upstream from Cryptids by Teruhashisama and Gemini-neon.
Local packaging: concatenated modules, narrowed import list,
   two terminal rfl steps for the narrower imports, updated Set spelling,
   scoped suppression of upstream proof-style lints only. -/
section SeszfyUpper
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

-- ===== IndexedTapeBridge =====

namespace GoldbachTM.Indexed
open Turing

abbrev Cell := Fin 2
abbrev Cmd (k : ℕ) := Cell × Dir × Fin k
abbrev Tab (k : ℕ) := Fin k → Cell → Option (Cmd k)
abbrev Cfg (k : ℕ) := Fin k × Tape Cell
abbrev Raw (k : ℕ) := Fin k × (ℤ → Bool)
abbrev RCmd (k : ℕ) := Bool × Bool × Fin k
abbrev RTab (k : ℕ) := Fin k → Option (RCmd k) × Option (RCmd k)

def bit (s : Cell) := decide (s = 1)
def index {k} (c : Cfg k) : Raw k := (c.1, fun i => bit (c.2.nth i))
def cmd {k} (a : Cmd k) : RCmd k :=
  (bit a.1, match a.2.1 with | .left => false | .right => true, a.2.2)
def format {k} (M : Tab k) : RTab k :=
  fun q => ((M q 0).map cmd,(M q 1).map cmd)
def step {k} (M : Tab k) (c : Cfg k) : Option (Cfg k) :=
  (M c.1 c.2.head).map fun (b,d,q) => (q, (c.2.write b).move d)
def rawStep {k} (M : RTab k) (c : Raw k) : Option (Raw k) :=
  let row := M c.1
  ((if c.2 0 then row.2 else row.1)).map fun (b,right,q) =>
    let δ : ℤ := if right then 1 else -1
    (q, fun i => let j := i + δ; if j = 0 then b else c.2 j)

private theorem move_write (T : Tape Cell) (b : Cell) (d : Dir) (i : ℤ) :
    bit (((T.write b).move d).nth i) =
      (let j := i + (match d with | .left => -1 | .right => 1);
       if j = 0 then bit b else bit (T.nth j)) := by
  cases d <;> simp only [Tape.move_left_nth,Tape.move_right_nth,Tape.write_nth, ← sub_eq_add_neg]
  all_goals split <;> simp_all

theorem step_index {k} (M : Tab k) (c : Cfg k) :
    rawStep (format M) (index c) = (step M c).map index := by
  rcases c with ⟨q,T⟩
  have h : T.head = 0 ∨ T.head = 1 := by
    exact (by decide : ∀ x : Fin 2, x = 0 ∨ x = 1) T.head
  rcases h with h|h <;> simp [rawStep,format,index,step,bit,h]
  all_goals cases hm : M q _ with
    | none => simp
    | some a =>
      rcases a with ⟨b,d,s⟩
      simp only [Option.map_some, Function.comp_apply, cmd, index, Option.some.injEq, Prod.mk.injEq, true_and]
      funext i
      cases d
      · simpa [bit,sub_eq_add_neg] using (move_write T b .left i).symm
      · simpa [bit,sub_eq_add_neg] using (move_write T b .right i).symm

def steps {α} (s : α → Option α) (c : α) : ℕ → Option α :=
  Nat.rec (motive := fun _ => Option α) (some c) (fun _ prev => prev.bind s)

theorem steps_index {k} (M : Tab k) (c : Cfg k) (n : ℕ) :
    steps (rawStep (format M)) (index c) n = (steps (step M) c n).map index := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (steps _ _ n).bind _ = ((steps _ _ n).bind _).map _
    rw [ih]
    cases h : steps (step M) c n with
    | none => rfl
    | some c' => exact step_index M c'

theorem reaches_index {k} (M : Tab k) (c d : Cfg k)
    (h : ∃ n : ℕ, 0 < n ∧ steps (step M) c n = some d) :
    ∃ n : ℕ, 0 < n ∧ steps (rawStep (format M)) (index c) n = some (index d) := by
  obtain ⟨n,hn,h⟩ := h
  exact ⟨n,hn,by rw [steps_index,h]; rfl⟩
end GoldbachTM.Indexed

#print axioms GoldbachTM.Indexed.reaches_index

-- ===== MacroVerifier =====
namespace GoldbachTM.Macro
open Set
abbrev Raw (k : ℕ) := Fin k × (ℤ → Bool)
abbrev Cmd (k : ℕ) := Bool × Bool × Fin k
abbrev Tab (k : ℕ) := Fin k → Bool → Option (Cmd k)
def delta (r : Bool) : ℤ := if r then 1 else -1
def step {k} (M : Tab k) (c : Raw k) : Option (Raw k) :=
  (M c.1 (c.2 0)).map fun (w,r,s) =>
    (s, fun i => let j := i + delta r; if j=0 then w else c.2 j)
def steps {α} (f : α → Option α) (c : α) : ℕ → Option α :=
  Nat.rec (motive := fun _ => Option α) (some c) (fun _ x => x.bind f)
def walk {k} (M : Tab k) (c d : Raw k) : Prop := ∃ n : ℕ, steps (step M) c n = some d
def reaches {k} (M : Tab k) (c d : Raw k) : Prop := ∃ n : ℕ, 0 < n ∧ steps (step M) c n = some d

theorem run_add {α} (f : α → Option α) (c d : α) (m n : ℕ)
    (hm : steps f c m = some d) : steps f c (m+n) = steps f d n := by
  induction n with
  | zero => exact hm
  | succ n ih => exact congrArg (fun x => x.bind f) ih
theorem walk_trans {k} {M : Tab k} {c d e} (h : walk M c d) (g : walk M d e) : walk M c e := by
  rcases h with ⟨m,hm⟩; rcases g with ⟨n,hn⟩
  exact ⟨m+n,(run_add _ _ _ _ _ hm).trans hn⟩
theorem reaches_trans_walk {k} {M : Tab k} {c d e} (h : reaches M c d) (g : walk M d e) : reaches M c e := by
  rcases h with ⟨m,hp,hm⟩; rcases g with ⟨n,hn⟩
  exact ⟨m+n,by omega,(run_add _ _ _ _ _ hm).trans hn⟩
theorem reaches_walk {k} {M : Tab k} {c d} (h : reaches M c d) : walk M c d := by
  rcases h with ⟨n,_,h⟩; exact ⟨n,h⟩

noncomputable def focus {k} (q : Fin k) (h : ℤ) (T : Set ℤ) : Raw k :=
  (q,fun i => by classical exact decide (h+i ∈ T))

theorem tick {k} (M : Tab k) (q s : Fin k) (h : ℤ) (T U : Set ℤ) (b w r : Bool)
    (hr : M q b = some (w,r,s)) (hb : h ∈ T ↔ b=true)
    (hu : ∀ x : ℤ, x ∈ U ↔ (x=h ∧ w=true) ∨ (x≠h ∧ x∈T)) :
    reaches M (focus q h T) (focus s (h+delta r) U) := by
  classical
  refine ⟨1,by decide,?_⟩
  change step M (focus q h T) = some (focus s (h+delta r) U)
  have hd : decide (h∈T) = b := by cases b <;> simp_all
  simp [step,focus,hd,hr]
  funext i
  by_cases hi : i+delta r=0
  · have hj : h+delta r+i=h := by omega
    simp [hi,hj,hu]
  · have hj : h+delta r+i≠h := by omega
    have he : h+(i+delta r)=h+delta r+i := by omega
    simp [hi,he,hu,hj]

theorem scan {k} (M : Tab k) (q : Fin k) (h : ℤ) (T : Set ℤ) (r : Bool) (n : ℕ)
    (hr : M q true = some (true,r,q)) (hs : ∀ j : ℕ, j<n → h + delta r * (j : ℤ) ∈ T) :
    walk M (focus q h T) (focus q (h+delta r*(n : ℤ)) T) := by
  induction n with
  | zero => simpa using (show walk M (focus q h T) (focus q h T) from ⟨0,rfl⟩)
  | succ n ih =>
    have hn : h+delta r*(n:ℤ) ∈ T := hs n (by omega)
    have hmove := tick M q q (h+delta r*(n:ℤ)) T T true true r hr (by simp [hn]) (by
      intro x; by_cases he : x=h+delta r*(n:ℤ) <;> simp_all)
    have combine := walk_trans (ih (fun j hj => hs j (by omega))) (reaches_walk hmove)
    convert combine using 2 <;> push_cast <;> ring
end GoldbachTM.Macro
#print axioms GoldbachTM.Macro.tick
#print axioms GoldbachTM.Macro.scan

-- ===== MacroCertificate19 =====
namespace GoldbachTM.Macro
open Set
def fixture : Tab 19 := fun q b => match q.val with
  | 0 => if b then some (true, false, 0) else some (true, false, 8)
  | 1 => if b then some (false, false, 1) else some (false, true, 10)
  | 2 => if b then some (false, false, 3) else some (false, true, 12)
  | 3 => if b then some (true, false, 11) else some (true, true, 15)
  | 4 => if b then some (false, false, 4) else some (true, true, 10)
  | 5 => if b then some (false, true, 6) else some (true, true, 5)
  | 6 => if b then some (true, true, 6) else some (true, true, 7)
  | 7 => if b then some (false, false, 9) else some (false, false, 0)
  | 8 => if b then some (true, true, 13) else some (true, true, 15)
  | 9 => if b then some (true, false, 9) else some (true, false, 4)
  | 10 => if b then some (true, false, 1) else some (false, true, 5)
  | 11 => if b then some (false, false, 11) else some (false, false, 1)
  | 12 => if b then some (false, true, 13) else some (true, true, 13)
  | 13 => if b then some (true, true, 14) else some (true, false, 16)
  | 14 => if b then some (true, true, 2) else none
  | 15 => if b then some (true, true, 15) else some (true, true, 16)
  | 16 => if b then some (true, false, 18) else some (false, false, 17)
  | 17 => if b then some (true, false, 17) else some (false, true, 2)
  | 18 => if b then some (false, false, 12) else some (false, false, 0)
  | _ => none

theorem leftComposite (P Q : ℕ) : reaches fixture (focus (15:Fin 19) ((P:ℤ) + 3) ({ x : ℤ | ((0) ≤ x ∧ x ≤ ((P:ℤ) + 2)) ∨ (((P:ℤ) + 4) ≤ x ∧ x ≤ ((P:ℤ) + (Q:ℤ) + 6)) } : Set ℤ)) (focus (12:Fin 19) (0) ({ x : ℤ | ((0) ≤ x ∧ x ≤ ((P:ℤ) + 1)) ∨ (((P:ℤ) + 3) ≤ x ∧ x ≤ ((P:ℤ) + (Q:ℤ) + 6)) } : Set ℤ)) := by
  let t0 : Set ℤ := ({ x : ℤ | ((0) ≤ x ∧ x ≤ ((P:ℤ) + 2)) ∨ (((P:ℤ) + 4) ≤ x ∧ x ≤ ((P:ℤ) + (Q:ℤ) + 6)) } : Set ℤ)
  let t1 : Set ℤ := ({ x : ℤ | ((0) ≤ x ∧ x ≤ ((P:ℤ) + (Q:ℤ) + 6)) } : Set ℤ)
  let t2 : Set ℤ := ({ x : ℤ | ((0) ≤ x ∧ x ≤ ((P:ℤ) + 1)) ∨ (((P:ℤ) + 4) ≤ x ∧ x ≤ ((P:ℤ) + (Q:ℤ) + 6)) } : Set ℤ)
  let t3 : Set ℤ := ({ x : ℤ | ((0) ≤ x ∧ x ≤ ((P:ℤ) + 1)) ∨ (((P:ℤ) + 3) ≤ x ∧ x ≤ ((P:ℤ) + (Q:ℤ) + 6)) } : Set ℤ)
  let t4 : Set ℤ := ({ x : ℤ | ((1) ≤ x ∧ x ≤ ((P:ℤ) + 1)) ∨ (((P:ℤ) + 3) ≤ x ∧ x ≤ ((P:ℤ) + (Q:ℤ) + 6)) } : Set ℤ)
  let t5 : Set ℤ := ({ x : ℤ | ((-1) ≤ x ∧ x ≤ (-1)) ∨ ((1) ≤ x ∧ x ≤ ((P:ℤ) + 1)) ∨ (((P:ℤ) + 3) ≤ x ∧ x ≤ ((P:ℤ) + (Q:ℤ) + 6)) } : Set ℤ)
  let t6 : Set ℤ := ({ x : ℤ | ((-1) ≤ x ∧ x ≤ ((P:ℤ) + 1)) ∨ (((P:ℤ) + 3) ≤ x ∧ x ≤ ((P:ℤ) + (Q:ℤ) + 6)) } : Set ℤ)
  have a0 : reaches fixture (focus (15:Fin 19) ((P:ℤ) + 3) t0) (focus (16:Fin 19) ((P:ℤ) + 4) t1) := by
    have g := tick fixture 15 16 ((P:ℤ) + 3) t0 t1 false true true (by decide) (by simp [t0] <;> omega) (by intro x; simp [t0,t1] <;> omega)
    have he : ((P:ℤ) + 3) + delta true = ((P:ℤ) + 4) := by simp [delta] <;> ring
    rw [he] at g
    exact g
  have a1 : walk fixture (focus (16:Fin 19) ((P:ℤ) + 4) t1) (focus (18:Fin 19) ((P:ℤ) + 3) t1) := by
    have g := tick fixture 16 18 ((P:ℤ) + 4) t1 t1 true true false (by decide) (by simp [t1] <;> omega) (by intro x; simp [t1] <;> omega)
    have he : ((P:ℤ) + 4) + delta false = ((P:ℤ) + 3) := by simp [delta] <;> ring
    rw [he] at g
    exact reaches_walk g
  have a2 : walk fixture (focus (18:Fin 19) ((P:ℤ) + 3) t1) (focus (12:Fin 19) ((P:ℤ) + 2) t0) := by
    have g := tick fixture 18 12 ((P:ℤ) + 3) t1 t0 true false false (by decide) (by simp [t1] <;> omega) (by intro x; simp [t1,t0] <;> omega)
    have he : ((P:ℤ) + 3) + delta false = ((P:ℤ) + 2) := by simp [delta] <;> ring
    rw [he] at g
    exact reaches_walk g
  have a3 : walk fixture (focus (12:Fin 19) ((P:ℤ) + 2) t0) (focus (13:Fin 19) ((P:ℤ) + 3) t2) := by
    have g := tick fixture 12 13 ((P:ℤ) + 2) t0 t2 true false true (by decide) (by simp [t0] <;> omega) (by intro x; simp [t0,t2] <;> omega)
    have he : ((P:ℤ) + 2) + delta true = ((P:ℤ) + 3) := by simp [delta] <;> ring
    rw [he] at g
    exact reaches_walk g
  have a4 : walk fixture (focus (13:Fin 19) ((P:ℤ) + 3) t2) (focus (16:Fin 19) ((P:ℤ) + 2) t3) := by
    have g := tick fixture 13 16 ((P:ℤ) + 3) t2 t3 false true false (by decide) (by simp [t2] <;> omega) (by intro x; simp [t2,t3] <;> omega)
    have he : ((P:ℤ) + 3) + delta false = ((P:ℤ) + 2) := by simp [delta] <;> ring
    rw [he] at g
    exact reaches_walk g
  have a5 : walk fixture (focus (16:Fin 19) ((P:ℤ) + 2) t3) (focus (17:Fin 19) ((P:ℤ) + 1) t3) := by
    have g := tick fixture 16 17 ((P:ℤ) + 2) t3 t3 false false false (by decide) (by simp [t3] <;> omega) (by intro x; simp [t3] <;> omega)
    have he : ((P:ℤ) + 2) + delta false = ((P:ℤ) + 1) := by simp [delta] <;> ring
    rw [he] at g
    exact reaches_walk g
  have a6 : walk fixture (focus (17:Fin 19) ((P:ℤ) + 1) t3) (focus (17:Fin 19) (-1) t3) := by
    have g := scan fixture 17 ((P:ℤ) + 1) t3 false (P + 2) (by decide) (by intro j hj; simp [t3,delta]; omega)
    have he : ((P:ℤ) + 1) + delta false * (((P + 2) : ℕ) : ℤ) = (-1) := by simp [delta] <;> ring
    rw [he] at g
    exact g
  have a7 : walk fixture (focus (17:Fin 19) (-1) t3) (focus (2:Fin 19) (0) t3) := by
    have g := tick fixture 17 2 (-1) t3 t3 false false true (by decide) (by simp [t3] <;> omega) (by intro x; simp [t3] <;> omega)
    have he : (-1) + delta true = (0) := by simp [delta] <;> ring
    rw [he] at g
    exact reaches_walk g
  have a8 : walk fixture (focus (2:Fin 19) (0) t3) (focus (3:Fin 19) (-1) t4) := by
    have g := tick fixture 2 3 (0) t3 t4 true false false (by decide) (by simp [t3] <;> omega) (by intro x; simp [t3,t4] <;> omega)
    have he : (0) + delta false = (-1) := by simp [delta] <;> ring
    rw [he] at g
    exact reaches_walk g
  have a9 : walk fixture (focus (3:Fin 19) (-1) t4) (focus (15:Fin 19) (0) t5) := by
    have g := tick fixture 3 15 (-1) t4 t5 false true true (by decide) (by simp [t4] <;> omega) (by intro x; simp [t4,t5] <;> omega)
    have he : (-1) + delta true = (0) := by simp [delta] <;> ring
    rw [he] at g
    exact reaches_walk g
  have a10 : walk fixture (focus (15:Fin 19) (0) t5) (focus (16:Fin 19) (1) t6) := by
    have g := tick fixture 15 16 (0) t5 t6 false true true (by decide) (by simp [t5] <;> omega) (by intro x; simp [t5,t6] <;> omega)
    have he : (0) + delta true = (1) := by simp [delta] <;> ring
    rw [he] at g
    exact reaches_walk g
  have a11 : walk fixture (focus (16:Fin 19) (1) t6) (focus (18:Fin 19) (0) t6) := by
    have g := tick fixture 16 18 (1) t6 t6 true true false (by decide) (by simp [t6] <;> omega) (by intro x; simp [t6] <;> omega)
    have he : (1) + delta false = (0) := by simp [delta] <;> ring
    rw [he] at g
    exact reaches_walk g
  have a12 : walk fixture (focus (18:Fin 19) (0) t6) (focus (12:Fin 19) (-1) t5) := by
    have g := tick fixture 18 12 (0) t6 t5 true false false (by decide) (by simp [t6] <;> omega) (by intro x; simp [t6,t5] <;> omega)
    have he : (0) + delta false = (-1) := by simp [delta] <;> ring
    rw [he] at g
    exact reaches_walk g
  have a13 : walk fixture (focus (12:Fin 19) (-1) t5) (focus (13:Fin 19) (0) t4) := by
    have g := tick fixture 12 13 (-1) t5 t4 true false true (by decide) (by simp [t5] <;> omega) (by intro x; simp [t5,t4] <;> omega)
    have he : (-1) + delta true = (0) := by simp [delta] <;> ring
    rw [he] at g
    exact reaches_walk g
  have a14 : walk fixture (focus (13:Fin 19) (0) t4) (focus (16:Fin 19) (-1) t3) := by
    have g := tick fixture 13 16 (0) t4 t3 false true false (by decide) (by simp [t4] <;> omega) (by intro x; simp [t4,t3] <;> omega)
    have he : (0) + delta false = (-1) := by simp [delta] <;> ring
    rw [he] at g
    exact reaches_walk g
  have a15 : walk fixture (focus (16:Fin 19) (-1) t3) (focus (17:Fin 19) (-2) t3) := by
    have g := tick fixture 16 17 (-1) t3 t3 false false false (by decide) (by simp [t3] <;> omega) (by intro x; simp [t3] <;> omega)
    have he : (-1) + delta false = (-2) := by simp [delta] <;> ring
    rw [he] at g
    exact reaches_walk g
  have a16 : walk fixture (focus (17:Fin 19) (-2) t3) (focus (2:Fin 19) (-1) t3) := by
    have g := tick fixture 17 2 (-2) t3 t3 false false true (by decide) (by simp [t3] <;> omega) (by intro x; simp [t3] <;> omega)
    have he : (-2) + delta true = (-1) := by simp [delta] <;> ring
    rw [he] at g
    exact reaches_walk g
  have a17 : walk fixture (focus (2:Fin 19) (-1) t3) (focus (12:Fin 19) (0) t3) := by
    have g := tick fixture 2 12 (-1) t3 t3 false false true (by decide) (by simp [t3] <;> omega) (by intro x; simp [t3] <;> omega)
    have he : (-1) + delta true = (0) := by simp [delta] <;> ring
    rw [he] at g
    exact reaches_walk g
  exact reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (a0) a1) a2) a3) a4) a5) a6) a7) a8) a9) a10) a11) a12) a13) a14) a15) a16) a17

theorem rightComposite (P Q : ℕ) : reaches fixture (focus (15:Fin 19) ((P:ℤ) + (Q:ℤ) + 7) ({ x : ℤ | ((1) ≤ x ∧ x ≤ ((P:ℤ) + 2)) ∨ (((P:ℤ) + 4) ≤ x ∧ x ≤ ((P:ℤ) + (Q:ℤ) + 6)) } : Set ℤ)) (focus (12:Fin 19) (1) ({ x : ℤ | ((1) ≤ x ∧ x ≤ ((P:ℤ) + 2)) ∨ (((P:ℤ) + 4) ≤ x ∧ x ≤ ((P:ℤ) + (Q:ℤ) + 7)) } : Set ℤ)) := by
  let t0 : Set ℤ := ({ x : ℤ | ((1) ≤ x ∧ x ≤ ((P:ℤ) + 2)) ∨ (((P:ℤ) + 4) ≤ x ∧ x ≤ ((P:ℤ) + (Q:ℤ) + 6)) } : Set ℤ)
  let t1 : Set ℤ := ({ x : ℤ | ((1) ≤ x ∧ x ≤ ((P:ℤ) + 2)) ∨ (((P:ℤ) + 4) ≤ x ∧ x ≤ ((P:ℤ) + (Q:ℤ) + 7)) } : Set ℤ)
  let t2 : Set ℤ := ({ x : ℤ | ((1) ≤ x ∧ x ≤ ((P:ℤ) + 2)) ∨ (((P:ℤ) + 5) ≤ x ∧ x ≤ ((P:ℤ) + (Q:ℤ) + 7)) } : Set ℤ)
  let t3 : Set ℤ := ({ x : ℤ | ((1) ≤ x ∧ x ≤ ((P:ℤ) + 3)) ∨ (((P:ℤ) + 5) ≤ x ∧ x ≤ ((P:ℤ) + (Q:ℤ) + 7)) } : Set ℤ)
  let t4 : Set ℤ := ({ x : ℤ | ((1) ≤ x ∧ x ≤ ((P:ℤ) + (Q:ℤ) + 7)) } : Set ℤ)
  let t5 : Set ℤ := ({ x : ℤ | ((2) ≤ x ∧ x ≤ ((P:ℤ) + 2)) ∨ (((P:ℤ) + 4) ≤ x ∧ x ≤ ((P:ℤ) + (Q:ℤ) + 7)) } : Set ℤ)
  let t6 : Set ℤ := ({ x : ℤ | ((0) ≤ x ∧ x ≤ (0)) ∨ ((2) ≤ x ∧ x ≤ ((P:ℤ) + 2)) ∨ (((P:ℤ) + 4) ≤ x ∧ x ≤ ((P:ℤ) + (Q:ℤ) + 7)) } : Set ℤ)
  let t7 : Set ℤ := ({ x : ℤ | ((0) ≤ x ∧ x ≤ ((P:ℤ) + 2)) ∨ (((P:ℤ) + 4) ≤ x ∧ x ≤ ((P:ℤ) + (Q:ℤ) + 7)) } : Set ℤ)
  have a0 : reaches fixture (focus (15:Fin 19) ((P:ℤ) + (Q:ℤ) + 7) t0) (focus (16:Fin 19) ((P:ℤ) + (Q:ℤ) + 8) t1) := by
    have g := tick fixture 15 16 ((P:ℤ) + (Q:ℤ) + 7) t0 t1 false true true (by decide) (by simp [t0] <;> omega) (by intro x; simp [t0,t1] <;> omega)
    have he : ((P:ℤ) + (Q:ℤ) + 7) + delta true = ((P:ℤ) + (Q:ℤ) + 8) := by simp [delta] <;> ring
    rw [he] at g
    exact g
  have a1 : walk fixture (focus (16:Fin 19) ((P:ℤ) + (Q:ℤ) + 8) t1) (focus (17:Fin 19) ((P:ℤ) + (Q:ℤ) + 7) t1) := by
    have g := tick fixture 16 17 ((P:ℤ) + (Q:ℤ) + 8) t1 t1 false false false (by decide) (by simp [t1] <;> omega) (by intro x; simp [t1] <;> omega)
    have he : ((P:ℤ) + (Q:ℤ) + 8) + delta false = ((P:ℤ) + (Q:ℤ) + 7) := by simp [delta] <;> ring
    rw [he] at g
    exact reaches_walk g
  have a2 : walk fixture (focus (17:Fin 19) ((P:ℤ) + (Q:ℤ) + 7) t1) (focus (17:Fin 19) ((P:ℤ) + 3) t1) := by
    have g := scan fixture 17 ((P:ℤ) + (Q:ℤ) + 7) t1 false (Q + 4) (by decide) (by intro j hj; simp [t1,delta]; omega)
    have he : ((P:ℤ) + (Q:ℤ) + 7) + delta false * (((Q + 4) : ℕ) : ℤ) = ((P:ℤ) + 3) := by simp [delta] <;> ring
    rw [he] at g
    exact g
  have a3 : walk fixture (focus (17:Fin 19) ((P:ℤ) + 3) t1) (focus (2:Fin 19) ((P:ℤ) + 4) t1) := by
    have g := tick fixture 17 2 ((P:ℤ) + 3) t1 t1 false false true (by decide) (by simp [t1] <;> omega) (by intro x; simp [t1] <;> omega)
    have he : ((P:ℤ) + 3) + delta true = ((P:ℤ) + 4) := by simp [delta] <;> ring
    rw [he] at g
    exact reaches_walk g
  have a4 : walk fixture (focus (2:Fin 19) ((P:ℤ) + 4) t1) (focus (3:Fin 19) ((P:ℤ) + 3) t2) := by
    have g := tick fixture 2 3 ((P:ℤ) + 4) t1 t2 true false false (by decide) (by simp [t1] <;> omega) (by intro x; simp [t1,t2] <;> omega)
    have he : ((P:ℤ) + 4) + delta false = ((P:ℤ) + 3) := by simp [delta] <;> ring
    rw [he] at g
    exact reaches_walk g
  have a5 : walk fixture (focus (3:Fin 19) ((P:ℤ) + 3) t2) (focus (15:Fin 19) ((P:ℤ) + 4) t3) := by
    have g := tick fixture 3 15 ((P:ℤ) + 3) t2 t3 false true true (by decide) (by simp [t2] <;> omega) (by intro x; simp [t2,t3] <;> omega)
    have he : ((P:ℤ) + 3) + delta true = ((P:ℤ) + 4) := by simp [delta] <;> ring
    rw [he] at g
    exact reaches_walk g
  have a6 : walk fixture (focus (15:Fin 19) ((P:ℤ) + 4) t3) (focus (16:Fin 19) ((P:ℤ) + 5) t4) := by
    have g := tick fixture 15 16 ((P:ℤ) + 4) t3 t4 false true true (by decide) (by simp [t3] <;> omega) (by intro x; simp [t3,t4] <;> omega)
    have he : ((P:ℤ) + 4) + delta true = ((P:ℤ) + 5) := by simp [delta] <;> ring
    rw [he] at g
    exact reaches_walk g
  have a7 : walk fixture (focus (16:Fin 19) ((P:ℤ) + 5) t4) (focus (18:Fin 19) ((P:ℤ) + 4) t4) := by
    have g := tick fixture 16 18 ((P:ℤ) + 5) t4 t4 true true false (by decide) (by simp [t4] <;> omega) (by intro x; simp [t4] <;> omega)
    have he : ((P:ℤ) + 5) + delta false = ((P:ℤ) + 4) := by simp [delta] <;> ring
    rw [he] at g
    exact reaches_walk g
  have a8 : walk fixture (focus (18:Fin 19) ((P:ℤ) + 4) t4) (focus (12:Fin 19) ((P:ℤ) + 3) t3) := by
    have g := tick fixture 18 12 ((P:ℤ) + 4) t4 t3 true false false (by decide) (by simp [t4] <;> omega) (by intro x; simp [t4,t3] <;> omega)
    have he : ((P:ℤ) + 4) + delta false = ((P:ℤ) + 3) := by simp [delta] <;> ring
    rw [he] at g
    exact reaches_walk g
  have a9 : walk fixture (focus (12:Fin 19) ((P:ℤ) + 3) t3) (focus (13:Fin 19) ((P:ℤ) + 4) t2) := by
    have g := tick fixture 12 13 ((P:ℤ) + 3) t3 t2 true false true (by decide) (by simp [t3] <;> omega) (by intro x; simp [t3,t2] <;> omega)
    have he : ((P:ℤ) + 3) + delta true = ((P:ℤ) + 4) := by simp [delta] <;> ring
    rw [he] at g
    exact reaches_walk g
  have a10 : walk fixture (focus (13:Fin 19) ((P:ℤ) + 4) t2) (focus (16:Fin 19) ((P:ℤ) + 3) t1) := by
    have g := tick fixture 13 16 ((P:ℤ) + 4) t2 t1 false true false (by decide) (by simp [t2] <;> omega) (by intro x; simp [t2,t1] <;> omega)
    have he : ((P:ℤ) + 4) + delta false = ((P:ℤ) + 3) := by simp [delta] <;> ring
    rw [he] at g
    exact reaches_walk g
  have a11 : walk fixture (focus (16:Fin 19) ((P:ℤ) + 3) t1) (focus (17:Fin 19) ((P:ℤ) + 2) t1) := by
    have g := tick fixture 16 17 ((P:ℤ) + 3) t1 t1 false false false (by decide) (by simp [t1] <;> omega) (by intro x; simp [t1] <;> omega)
    have he : ((P:ℤ) + 3) + delta false = ((P:ℤ) + 2) := by simp [delta] <;> ring
    rw [he] at g
    exact reaches_walk g
  have a12 : walk fixture (focus (17:Fin 19) ((P:ℤ) + 2) t1) (focus (17:Fin 19) (0) t1) := by
    have g := scan fixture 17 ((P:ℤ) + 2) t1 false (P + 2) (by decide) (by intro j hj; simp [t1,delta]; omega)
    have he : ((P:ℤ) + 2) + delta false * (((P + 2) : ℕ) : ℤ) = (0) := by simp [delta] <;> ring
    rw [he] at g
    exact g
  have a13 : walk fixture (focus (17:Fin 19) (0) t1) (focus (2:Fin 19) (1) t1) := by
    have g := tick fixture 17 2 (0) t1 t1 false false true (by decide) (by simp [t1] <;> omega) (by intro x; simp [t1] <;> omega)
    have he : (0) + delta true = (1) := by simp [delta] <;> ring
    rw [he] at g
    exact reaches_walk g
  have a14 : walk fixture (focus (2:Fin 19) (1) t1) (focus (3:Fin 19) (0) t5) := by
    have g := tick fixture 2 3 (1) t1 t5 true false false (by decide) (by simp [t1] <;> omega) (by intro x; simp [t1,t5] <;> omega)
    have he : (1) + delta false = (0) := by simp [delta] <;> ring
    rw [he] at g
    exact reaches_walk g
  have a15 : walk fixture (focus (3:Fin 19) (0) t5) (focus (15:Fin 19) (1) t6) := by
    have g := tick fixture 3 15 (0) t5 t6 false true true (by decide) (by simp [t5] <;> omega) (by intro x; simp [t5,t6] <;> omega)
    have he : (0) + delta true = (1) := by simp [delta] <;> ring
    rw [he] at g
    exact reaches_walk g
  have a16 : walk fixture (focus (15:Fin 19) (1) t6) (focus (16:Fin 19) (2) t7) := by
    have g := tick fixture 15 16 (1) t6 t7 false true true (by decide) (by simp [t6] <;> omega) (by intro x; simp [t6,t7] <;> omega)
    have he : (1) + delta true = (2) := by simp [delta] <;> ring
    rw [he] at g
    exact reaches_walk g
  have a17 : walk fixture (focus (16:Fin 19) (2) t7) (focus (18:Fin 19) (1) t7) := by
    have g := tick fixture 16 18 (2) t7 t7 true true false (by decide) (by simp [t7] <;> omega) (by intro x; simp [t7] <;> omega)
    have he : (2) + delta false = (1) := by simp [delta] <;> ring
    rw [he] at g
    exact reaches_walk g
  have a18 : walk fixture (focus (18:Fin 19) (1) t7) (focus (12:Fin 19) (0) t6) := by
    have g := tick fixture 18 12 (1) t7 t6 true false false (by decide) (by simp [t7] <;> omega) (by intro x; simp [t7,t6] <;> omega)
    have he : (1) + delta false = (0) := by simp [delta] <;> ring
    rw [he] at g
    exact reaches_walk g
  have a19 : walk fixture (focus (12:Fin 19) (0) t6) (focus (13:Fin 19) (1) t5) := by
    have g := tick fixture 12 13 (0) t6 t5 true false true (by decide) (by simp [t6] <;> omega) (by intro x; simp [t6,t5] <;> omega)
    have he : (0) + delta true = (1) := by simp [delta] <;> ring
    rw [he] at g
    exact reaches_walk g
  have a20 : walk fixture (focus (13:Fin 19) (1) t5) (focus (16:Fin 19) (0) t1) := by
    have g := tick fixture 13 16 (1) t5 t1 false true false (by decide) (by simp [t5] <;> omega) (by intro x; simp [t5,t1] <;> omega)
    have he : (1) + delta false = (0) := by simp [delta] <;> ring
    rw [he] at g
    exact reaches_walk g
  have a21 : walk fixture (focus (16:Fin 19) (0) t1) (focus (17:Fin 19) (-1) t1) := by
    have g := tick fixture 16 17 (0) t1 t1 false false false (by decide) (by simp [t1] <;> omega) (by intro x; simp [t1] <;> omega)
    have he : (0) + delta false = (-1) := by simp [delta] <;> ring
    rw [he] at g
    exact reaches_walk g
  have a22 : walk fixture (focus (17:Fin 19) (-1) t1) (focus (2:Fin 19) (0) t1) := by
    have g := tick fixture 17 2 (-1) t1 t1 false false true (by decide) (by simp [t1] <;> omega) (by intro x; simp [t1] <;> omega)
    have he : (-1) + delta true = (0) := by simp [delta] <;> ring
    rw [he] at g
    exact reaches_walk g
  have a23 : walk fixture (focus (2:Fin 19) (0) t1) (focus (12:Fin 19) (1) t1) := by
    have g := tick fixture 2 12 (0) t1 t1 false false true (by decide) (by simp [t1] <;> omega) (by intro x; simp [t1] <;> omega)
    have he : (0) + delta true = (1) := by simp [delta] <;> ring
    rw [he] at g
    exact reaches_walk g
  exact reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (a0) a1) a2) a3) a4) a5) a6) a7) a8) a9) a10) a11) a12) a13) a14) a15) a16) a17) a18) a19) a20) a21) a22) a23

theorem bothPrime (P Q : ℕ) : reaches fixture (focus (12:Fin 19) ((P:ℤ) + (Q:ℤ) + 8) ({ x : ℤ | ((1) ≤ x ∧ x ≤ ((P:ℤ) + 2)) ∨ (((P:ℤ) + 5) ≤ x ∧ x ≤ ((P:ℤ) + (Q:ℤ) + 6)) } : Set ℤ)) (focus (12:Fin 19) (1) ({ x : ℤ | ((1) ≤ x ∧ x ≤ ((P:ℤ) + (Q:ℤ) + 5)) ∨ (((P:ℤ) + (Q:ℤ) + 7) ≤ x ∧ x ≤ ((P:ℤ) + (Q:ℤ) + 9)) } : Set ℤ)) := by
  let t0 : Set ℤ := ({ x : ℤ | ((1) ≤ x ∧ x ≤ ((P:ℤ) + 2)) ∨ (((P:ℤ) + 5) ≤ x ∧ x ≤ ((P:ℤ) + (Q:ℤ) + 6)) } : Set ℤ)
  let t1 : Set ℤ := ({ x : ℤ | ((1) ≤ x ∧ x ≤ ((P:ℤ) + 2)) ∨ (((P:ℤ) + 5) ≤ x ∧ x ≤ ((P:ℤ) + (Q:ℤ) + 6)) ∨ (((P:ℤ) + (Q:ℤ) + 8) ≤ x ∧ x ≤ ((P:ℤ) + (Q:ℤ) + 8)) } : Set ℤ)
  let t2 : Set ℤ := ({ x : ℤ | ((1) ≤ x ∧ x ≤ ((P:ℤ) + 2)) ∨ (((P:ℤ) + 5) ≤ x ∧ x ≤ ((P:ℤ) + (Q:ℤ) + 6)) ∨ (((P:ℤ) + (Q:ℤ) + 8) ≤ x ∧ x ≤ ((P:ℤ) + (Q:ℤ) + 9)) } : Set ℤ)
  let t3 : Set ℤ := ({ x : ℤ | ((1) ≤ x ∧ x ≤ ((P:ℤ) + 2)) ∨ (((P:ℤ) + 4) ≤ x ∧ x ≤ ((P:ℤ) + (Q:ℤ) + 6)) ∨ (((P:ℤ) + (Q:ℤ) + 8) ≤ x ∧ x ≤ ((P:ℤ) + (Q:ℤ) + 9)) } : Set ℤ)
  let t4 : Set ℤ := ({ x : ℤ | ((1) ≤ x ∧ x ≤ ((P:ℤ) + (Q:ℤ) + 6)) ∨ (((P:ℤ) + (Q:ℤ) + 8) ≤ x ∧ x ≤ ((P:ℤ) + (Q:ℤ) + 9)) } : Set ℤ)
  let t5 : Set ℤ := ({ x : ℤ | ((1) ≤ x ∧ x ≤ ((P:ℤ) + (Q:ℤ) + 9)) } : Set ℤ)
  let t6 : Set ℤ := ({ x : ℤ | ((1) ≤ x ∧ x ≤ ((P:ℤ) + (Q:ℤ) + 5)) ∨ (((P:ℤ) + (Q:ℤ) + 8) ≤ x ∧ x ≤ ((P:ℤ) + (Q:ℤ) + 9)) } : Set ℤ)
  let t7 : Set ℤ := ({ x : ℤ | ((1) ≤ x ∧ x ≤ ((P:ℤ) + (Q:ℤ) + 5)) ∨ (((P:ℤ) + (Q:ℤ) + 7) ≤ x ∧ x ≤ ((P:ℤ) + (Q:ℤ) + 9)) } : Set ℤ)
  let t8 : Set ℤ := ({ x : ℤ | ((2) ≤ x ∧ x ≤ ((P:ℤ) + (Q:ℤ) + 5)) ∨ (((P:ℤ) + (Q:ℤ) + 7) ≤ x ∧ x ≤ ((P:ℤ) + (Q:ℤ) + 9)) } : Set ℤ)
  let t9 : Set ℤ := ({ x : ℤ | ((0) ≤ x ∧ x ≤ (0)) ∨ ((2) ≤ x ∧ x ≤ ((P:ℤ) + (Q:ℤ) + 5)) ∨ (((P:ℤ) + (Q:ℤ) + 7) ≤ x ∧ x ≤ ((P:ℤ) + (Q:ℤ) + 9)) } : Set ℤ)
  let t10 : Set ℤ := ({ x : ℤ | ((0) ≤ x ∧ x ≤ ((P:ℤ) + (Q:ℤ) + 5)) ∨ (((P:ℤ) + (Q:ℤ) + 7) ≤ x ∧ x ≤ ((P:ℤ) + (Q:ℤ) + 9)) } : Set ℤ)
  have a0 : reaches fixture (focus (12:Fin 19) ((P:ℤ) + (Q:ℤ) + 8) t0) (focus (13:Fin 19) ((P:ℤ) + (Q:ℤ) + 9) t1) := by
    have g := tick fixture 12 13 ((P:ℤ) + (Q:ℤ) + 8) t0 t1 false true true (by decide) (by simp [t0] <;> omega) (by intro x; simp [t0,t1] <;> omega)
    have he : ((P:ℤ) + (Q:ℤ) + 8) + delta true = ((P:ℤ) + (Q:ℤ) + 9) := by simp [delta] <;> ring
    rw [he] at g
    exact g
  have a1 : walk fixture (focus (13:Fin 19) ((P:ℤ) + (Q:ℤ) + 9) t1) (focus (16:Fin 19) ((P:ℤ) + (Q:ℤ) + 8) t2) := by
    have g := tick fixture 13 16 ((P:ℤ) + (Q:ℤ) + 9) t1 t2 false true false (by decide) (by simp [t1] <;> omega) (by intro x; simp [t1,t2] <;> omega)
    have he : ((P:ℤ) + (Q:ℤ) + 9) + delta false = ((P:ℤ) + (Q:ℤ) + 8) := by simp [delta] <;> ring
    rw [he] at g
    exact reaches_walk g
  have a2 : walk fixture (focus (16:Fin 19) ((P:ℤ) + (Q:ℤ) + 8) t2) (focus (18:Fin 19) ((P:ℤ) + (Q:ℤ) + 7) t2) := by
    have g := tick fixture 16 18 ((P:ℤ) + (Q:ℤ) + 8) t2 t2 true true false (by decide) (by simp [t2] <;> omega) (by intro x; simp [t2] <;> omega)
    have he : ((P:ℤ) + (Q:ℤ) + 8) + delta false = ((P:ℤ) + (Q:ℤ) + 7) := by simp [delta] <;> ring
    rw [he] at g
    exact reaches_walk g
  have a3 : walk fixture (focus (18:Fin 19) ((P:ℤ) + (Q:ℤ) + 7) t2) (focus (0:Fin 19) ((P:ℤ) + (Q:ℤ) + 6) t2) := by
    have g := tick fixture 18 0 ((P:ℤ) + (Q:ℤ) + 7) t2 t2 false false false (by decide) (by simp [t2] <;> omega) (by intro x; simp [t2] <;> omega)
    have he : ((P:ℤ) + (Q:ℤ) + 7) + delta false = ((P:ℤ) + (Q:ℤ) + 6) := by simp [delta] <;> ring
    rw [he] at g
    exact reaches_walk g
  have a4 : walk fixture (focus (0:Fin 19) ((P:ℤ) + (Q:ℤ) + 6) t2) (focus (0:Fin 19) ((P:ℤ) + 4) t2) := by
    have g := scan fixture 0 ((P:ℤ) + (Q:ℤ) + 6) t2 false (Q + 2) (by decide) (by intro j hj; simp [t2,delta]; omega)
    have he : ((P:ℤ) + (Q:ℤ) + 6) + delta false * (((Q + 2) : ℕ) : ℤ) = ((P:ℤ) + 4) := by simp [delta] <;> ring
    rw [he] at g
    exact g
  have a5 : walk fixture (focus (0:Fin 19) ((P:ℤ) + 4) t2) (focus (8:Fin 19) ((P:ℤ) + 3) t3) := by
    have g := tick fixture 0 8 ((P:ℤ) + 4) t2 t3 false true false (by decide) (by simp [t2] <;> omega) (by intro x; simp [t2,t3] <;> omega)
    have he : ((P:ℤ) + 4) + delta false = ((P:ℤ) + 3) := by simp [delta] <;> ring
    rw [he] at g
    exact reaches_walk g
  have a6 : walk fixture (focus (8:Fin 19) ((P:ℤ) + 3) t3) (focus (15:Fin 19) ((P:ℤ) + 4) t4) := by
    have g := tick fixture 8 15 ((P:ℤ) + 3) t3 t4 false true true (by decide) (by simp [t3] <;> omega) (by intro x; simp [t3,t4] <;> omega)
    have he : ((P:ℤ) + 3) + delta true = ((P:ℤ) + 4) := by simp [delta] <;> ring
    rw [he] at g
    exact reaches_walk g
  have a7 : walk fixture (focus (15:Fin 19) ((P:ℤ) + 4) t4) (focus (15:Fin 19) ((P:ℤ) + (Q:ℤ) + 7) t4) := by
    have g := scan fixture 15 ((P:ℤ) + 4) t4 true (Q + 3) (by decide) (by intro j hj; simp [t4,delta]; omega)
    have he : ((P:ℤ) + 4) + delta true * (((Q + 3) : ℕ) : ℤ) = ((P:ℤ) + (Q:ℤ) + 7) := by simp [delta] <;> ring
    rw [he] at g
    exact g
  have a8 : walk fixture (focus (15:Fin 19) ((P:ℤ) + (Q:ℤ) + 7) t4) (focus (16:Fin 19) ((P:ℤ) + (Q:ℤ) + 8) t5) := by
    have g := tick fixture 15 16 ((P:ℤ) + (Q:ℤ) + 7) t4 t5 false true true (by decide) (by simp [t4] <;> omega) (by intro x; simp [t4,t5] <;> omega)
    have he : ((P:ℤ) + (Q:ℤ) + 7) + delta true = ((P:ℤ) + (Q:ℤ) + 8) := by simp [delta] <;> ring
    rw [he] at g
    exact reaches_walk g
  have a9 : walk fixture (focus (16:Fin 19) ((P:ℤ) + (Q:ℤ) + 8) t5) (focus (18:Fin 19) ((P:ℤ) + (Q:ℤ) + 7) t5) := by
    have g := tick fixture 16 18 ((P:ℤ) + (Q:ℤ) + 8) t5 t5 true true false (by decide) (by simp [t5] <;> omega) (by intro x; simp [t5] <;> omega)
    have he : ((P:ℤ) + (Q:ℤ) + 8) + delta false = ((P:ℤ) + (Q:ℤ) + 7) := by simp [delta] <;> ring
    rw [he] at g
    exact reaches_walk g
  have a10 : walk fixture (focus (18:Fin 19) ((P:ℤ) + (Q:ℤ) + 7) t5) (focus (12:Fin 19) ((P:ℤ) + (Q:ℤ) + 6) t4) := by
    have g := tick fixture 18 12 ((P:ℤ) + (Q:ℤ) + 7) t5 t4 true false false (by decide) (by simp [t5] <;> omega) (by intro x; simp [t5,t4] <;> omega)
    have he : ((P:ℤ) + (Q:ℤ) + 7) + delta false = ((P:ℤ) + (Q:ℤ) + 6) := by simp [delta] <;> ring
    rw [he] at g
    exact reaches_walk g
  have a11 : walk fixture (focus (12:Fin 19) ((P:ℤ) + (Q:ℤ) + 6) t4) (focus (13:Fin 19) ((P:ℤ) + (Q:ℤ) + 7) t6) := by
    have g := tick fixture 12 13 ((P:ℤ) + (Q:ℤ) + 6) t4 t6 true false true (by decide) (by simp [t4] <;> omega) (by intro x; simp [t4,t6] <;> omega)
    have he : ((P:ℤ) + (Q:ℤ) + 6) + delta true = ((P:ℤ) + (Q:ℤ) + 7) := by simp [delta] <;> ring
    rw [he] at g
    exact reaches_walk g
  have a12 : walk fixture (focus (13:Fin 19) ((P:ℤ) + (Q:ℤ) + 7) t6) (focus (16:Fin 19) ((P:ℤ) + (Q:ℤ) + 6) t7) := by
    have g := tick fixture 13 16 ((P:ℤ) + (Q:ℤ) + 7) t6 t7 false true false (by decide) (by simp [t6] <;> omega) (by intro x; simp [t6,t7] <;> omega)
    have he : ((P:ℤ) + (Q:ℤ) + 7) + delta false = ((P:ℤ) + (Q:ℤ) + 6) := by simp [delta] <;> ring
    rw [he] at g
    exact reaches_walk g
  have a13 : walk fixture (focus (16:Fin 19) ((P:ℤ) + (Q:ℤ) + 6) t7) (focus (17:Fin 19) ((P:ℤ) + (Q:ℤ) + 5) t7) := by
    have g := tick fixture 16 17 ((P:ℤ) + (Q:ℤ) + 6) t7 t7 false false false (by decide) (by simp [t7] <;> omega) (by intro x; simp [t7] <;> omega)
    have he : ((P:ℤ) + (Q:ℤ) + 6) + delta false = ((P:ℤ) + (Q:ℤ) + 5) := by simp [delta] <;> ring
    rw [he] at g
    exact reaches_walk g
  have a14 : walk fixture (focus (17:Fin 19) ((P:ℤ) + (Q:ℤ) + 5) t7) (focus (17:Fin 19) (0) t7) := by
    have g := scan fixture 17 ((P:ℤ) + (Q:ℤ) + 5) t7 false (P + Q + 5) (by decide) (by intro j hj; simp [t7,delta]; omega)
    have he : ((P:ℤ) + (Q:ℤ) + 5) + delta false * (((P + Q + 5) : ℕ) : ℤ) = (0) := by simp [delta] <;> ring
    rw [he] at g
    exact g
  have a15 : walk fixture (focus (17:Fin 19) (0) t7) (focus (2:Fin 19) (1) t7) := by
    have g := tick fixture 17 2 (0) t7 t7 false false true (by decide) (by simp [t7] <;> omega) (by intro x; simp [t7] <;> omega)
    have he : (0) + delta true = (1) := by simp [delta] <;> ring
    rw [he] at g
    exact reaches_walk g
  have a16 : walk fixture (focus (2:Fin 19) (1) t7) (focus (3:Fin 19) (0) t8) := by
    have g := tick fixture 2 3 (1) t7 t8 true false false (by decide) (by simp [t7] <;> omega) (by intro x; simp [t7,t8] <;> omega)
    have he : (1) + delta false = (0) := by simp [delta] <;> ring
    rw [he] at g
    exact reaches_walk g
  have a17 : walk fixture (focus (3:Fin 19) (0) t8) (focus (15:Fin 19) (1) t9) := by
    have g := tick fixture 3 15 (0) t8 t9 false true true (by decide) (by simp [t8] <;> omega) (by intro x; simp [t8,t9] <;> omega)
    have he : (0) + delta true = (1) := by simp [delta] <;> ring
    rw [he] at g
    exact reaches_walk g
  have a18 : walk fixture (focus (15:Fin 19) (1) t9) (focus (16:Fin 19) (2) t10) := by
    have g := tick fixture 15 16 (1) t9 t10 false true true (by decide) (by simp [t9] <;> omega) (by intro x; simp [t9,t10] <;> omega)
    have he : (1) + delta true = (2) := by simp [delta] <;> ring
    rw [he] at g
    exact reaches_walk g
  have a19 : walk fixture (focus (16:Fin 19) (2) t10) (focus (18:Fin 19) (1) t10) := by
    have g := tick fixture 16 18 (2) t10 t10 true true false (by decide) (by simp [t10] <;> omega) (by intro x; simp [t10] <;> omega)
    have he : (2) + delta false = (1) := by simp [delta] <;> ring
    rw [he] at g
    exact reaches_walk g
  have a20 : walk fixture (focus (18:Fin 19) (1) t10) (focus (12:Fin 19) (0) t9) := by
    have g := tick fixture 18 12 (1) t10 t9 true false false (by decide) (by simp [t10] <;> omega) (by intro x; simp [t10,t9] <;> omega)
    have he : (1) + delta false = (0) := by simp [delta] <;> ring
    rw [he] at g
    exact reaches_walk g
  have a21 : walk fixture (focus (12:Fin 19) (0) t9) (focus (13:Fin 19) (1) t8) := by
    have g := tick fixture 12 13 (0) t9 t8 true false true (by decide) (by simp [t9] <;> omega) (by intro x; simp [t9,t8] <;> omega)
    have he : (0) + delta true = (1) := by simp [delta] <;> ring
    rw [he] at g
    exact reaches_walk g
  have a22 : walk fixture (focus (13:Fin 19) (1) t8) (focus (16:Fin 19) (0) t7) := by
    have g := tick fixture 13 16 (1) t8 t7 false true false (by decide) (by simp [t8] <;> omega) (by intro x; simp [t8,t7] <;> omega)
    have he : (1) + delta false = (0) := by simp [delta] <;> ring
    rw [he] at g
    exact reaches_walk g
  have a23 : walk fixture (focus (16:Fin 19) (0) t7) (focus (17:Fin 19) (-1) t7) := by
    have g := tick fixture 16 17 (0) t7 t7 false false false (by decide) (by simp [t7] <;> omega) (by intro x; simp [t7] <;> omega)
    have he : (0) + delta false = (-1) := by simp [delta] <;> ring
    rw [he] at g
    exact reaches_walk g
  have a24 : walk fixture (focus (17:Fin 19) (-1) t7) (focus (2:Fin 19) (0) t7) := by
    have g := tick fixture 17 2 (-1) t7 t7 false false true (by decide) (by simp [t7] <;> omega) (by intro x; simp [t7] <;> omega)
    have he : (-1) + delta true = (0) := by simp [delta] <;> ring
    rw [he] at g
    exact reaches_walk g
  have a25 : walk fixture (focus (2:Fin 19) (0) t7) (focus (12:Fin 19) (1) t7) := by
    have g := tick fixture 2 12 (0) t7 t7 false false true (by decide) (by simp [t7] <;> omega) (by intro x; simp [t7] <;> omega)
    have he : (0) + delta true = (1) := by simp [delta] <;> ring
    rw [he] at g
    exact reaches_walk g
  exact reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (a0) a1) a2) a3) a4) a5) a6) a7) a8) a9) a10) a11) a12) a13) a14) a15) a16) a17) a18) a19) a20) a21) a22) a23) a24) a25

end GoldbachTM.Macro
#print axioms GoldbachTM.Macro.leftComposite
#print axioms GoldbachTM.Macro.rightComposite
#print axioms GoldbachTM.Macro.bothPrime

-- ===== PrimeKernel19 =====
/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/- Adapted trial-division core from Cryptids.Goldbach19 by Teruhashisama with Gemini-neon, based on Andrew Yao, Yijun Leng, Maxence Faldor and Moritz Firsching. Numerical state relabeling and different outer table for the local Goldbach19 candidate. -/
namespace GoldbachTM.Kernel19
open Turing
abbrev Cfg (k _ : ℕ) := GoldbachTM.Indexed.Cfg k
structure Machine (k : ℕ) where
  transition : GoldbachTM.Indexed.Tab k
def step {k} (M : Machine k) (c : Cfg k 2) : Option (Cfg k 2) :=
  (M.transition c.1 c.2.head).map fun (b,d,q) => (q, (c.2.write b).move d)
def nSteps {k} (M : Machine k) (n : ℕ) (c : Cfg k 2) := Macro.steps (step M) c n
theorem step_one {k} {M : Machine k} {c d : Cfg k 2} (h : step M c = some d) :
    nSteps M 1 c = some d := h
theorem nSteps_bind_eq {k} {M : Machine k} {c d e : Cfg k 2} {m n : ℕ} (h : nSteps M m c = some d)
    (g : nSteps M n d = some e) : nSteps M (m+n) c = some e := (Macro.run_add _ _ _ _ _ h).trans g
def ones : ℕ → ListBlank (Fin 2) → ListBlank (Fin 2)
  | 0,X => X
  | n+1,X => (ones n X).cons 1
theorem ones_succ' (n : ℕ) (X : ListBlank (Fin 2)) : ones (n+1) X = ones n (X.cons 1) := by
  induction n generalizing X with
  | zero => rfl
  | succ n ih => exact congrArg (fun t => t.cons 1) (ih X)
theorem ones_add (a b : ℕ) (X : ListBlank (Fin 2)) : ones (a+b) X = ones a (ones b X) := by
  induction a with
  | zero => simp [ones]
  | succ a ih => rw [Nat.succ_add]; exact congrArg (fun t => t.cons 1) ih
def mkL (L R : ListBlank (Fin 2)) : Tape (Fin 2) := ⟨L.head,L.tail,R⟩
def NoFactorFrom (n p : ℕ) : Prop := ∀ m : ℕ, n + 2 ≤ m → m < p → ¬ m ∣ p
def IsPrime (p : ℕ) : Prop := 2≤p ∧ NoFactorFrom 0 p
theorem isPrime_iff (p : ℕ) : IsPrime p ↔ p.Prime := Nat.prime_def_lt'.symm

def table : GoldbachTM.Indexed.Tab 19 := fun q b => match q.val with
  | 0 => if b = 1 then some (1,.left,0) else some (1,.left,8)
  | 1 => if b = 1 then some (0,.left,1) else some (0,.right,10)
  | 2 => if b = 1 then some (0,.left,3) else some (0,.right,12)
  | 3 => if b = 1 then some (1,.left,11) else some (1,.right,15)
  | 4 => if b = 1 then some (0,.left,4) else some (1,.right,10)
  | 5 => if b = 1 then some (0,.right,6) else some (1,.right,5)
  | 6 => if b = 1 then some (1,.right,6) else some (1,.right,7)
  | 7 => if b = 1 then some (0,.left,9) else some (0,.left,0)
  | 8 => if b = 1 then some (1,.right,13) else some (1,.right,15)
  | 9 => if b = 1 then some (1,.left,9) else some (1,.left,4)
  | 10 => if b = 1 then some (1,.left,1) else some (0,.right,5)
  | 11 => if b = 1 then some (0,.left,11) else some (0,.left,1)
  | 12 => if b = 1 then some (0,.right,13) else some (1,.right,13)
  | 13 => if b = 1 then some (1,.right,14) else some (1,.left,16)
  | 14 => if b = 1 then some (1,.right,2) else none
  | 15 => if b = 1 then some (1,.right,15) else some (1,.right,16)
  | 16 => if b = 1 then some (1,.left,18) else some (0,.left,17)
  | 17 => if b = 1 then some (1,.left,17) else some (0,.right,2)
  | 18 => if b = 1 then some (0,.left,12) else some (0,.left,0)
  | _ => none
abbrev goldbach19 : Machine 19 := ⟨table⟩
private def zeros : ℕ → ListBlank (Fin 2) → ListBlank (Fin 2)
  | 0, X => X
  | k + 1, X => (zeros k X).cons 0

private theorem zeros_zero (X : ListBlank (Fin 2)) : zeros 0 X = X := rfl

private theorem zeros_succ (k : ℕ) (X : ListBlank (Fin 2)) :
    zeros (k + 1) X = (zeros k X).cons 0 := rfl

private theorem zeros_add (a b : ℕ) (X : ListBlank (Fin 2)) :
    zeros (a + b) X = zeros a (zeros b X) := by
  induction a with
  | zero => simp [zeros_zero]
  | succ a ih => rw [Nat.succ_add, zeros_succ, zeros_succ, ih]

private theorem zeros_succ_right (k : ℕ) (X : ListBlank (Fin 2)) :
    zeros (k + 1) X = zeros k (X.cons 0) := by
  rw [zeros_add]; rfl

private theorem ones_zero (X : ListBlank (Fin 2)) : ones 0 X = X := rfl

private theorem ones_succ (k : ℕ) (X : ListBlank (Fin 2)) :
    ones (k + 1) X = (ones k X).cons 1 := rfl

private theorem mk'_cons (L R : ListBlank (Fin 2)) (a : Fin 2) :
    Tape.mk' L (R.cons a) = ⟨a, L, R⟩ := by
  simp only [Tape.mk', ListBlank.head_cons, ListBlank.tail_cons]

private theorem mkL_cons (L R : ListBlank (Fin 2)) (a : Fin 2) :
    mkL (L.cons a) R = ⟨a, L, R⟩ := by
  simp only [mkL, ListBlank.head_cons, ListBlank.tail_cons]

private theorem stepR {q q' : Fin 19} {a b : Fin 2}
    (h : goldbach19.transition q a = some (b, .right, q'))
    (L R : ListBlank (Fin 2)) :
    step goldbach19 ⟨q, ⟨a, L, R⟩⟩ = some ⟨q', Tape.mk' (L.cons b) R⟩ := by
  change table q a = _ at h
  simp only [step]
  change (Option.map _ (table q a)) = _
  rw [h]
  rfl

private theorem stepL {q q' : Fin 19} {a b : Fin 2}
    (h : goldbach19.transition q a = some (b, .left, q'))
    (L R : ListBlank (Fin 2)) :
    step goldbach19 ⟨q, ⟨a, L, R⟩⟩ = some ⟨q', mkL L (R.cons b)⟩ := by
  change table q a = _ at h
  simp only [step]
  change (Option.map _ (table q a)) = _
  rw [h]
  rfl

private def Reach (c₁ c₂ : Cfg 19 2) : Prop :=
  ∃ s : ℕ, nSteps goldbach19 s c₁ = some c₂

def ReachPos (c₁ c₂ : Cfg 19 2) : Prop :=
  ∃ s : ℕ, 1 ≤ s ∧ nSteps goldbach19 s c₁ = some c₂

private theorem reach_refl (c : Cfg 19 2) : Reach c c := ⟨0, rfl⟩

private theorem reach_one {c₁ c₂ : Cfg 19 2} (h : step goldbach19 c₁ = some c₂) :
    Reach c₁ c₂ :=
  ⟨1, step_one h⟩

private theorem reachPos_one {c₁ c₂ : Cfg 19 2} (h : step goldbach19 c₁ = some c₂) :
    ReachPos c₁ c₂ :=
  ⟨1, le_rfl, step_one h⟩

private theorem reach_trans {c₁ c₂ c₃ : Cfg 19 2} (h₁ : Reach c₁ c₂) (h₂ : Reach c₂ c₃) :
    Reach c₁ c₃ := by
  obtain ⟨s₁, hs₁⟩ := h₁
  obtain ⟨s₂, hs₂⟩ := h₂
  exact ⟨s₁ + s₂, nSteps_bind_eq hs₁ hs₂⟩

private theorem reachPos_trans {c₁ c₂ c₃ : Cfg 19 2} (h₁ : ReachPos c₁ c₂) (h₂ : ReachPos c₂ c₃) :
    ReachPos c₁ c₃ := by
  obtain ⟨s₁, hs₁p, hs₁⟩ := h₁
  obtain ⟨s₂, _, hs₂⟩ := h₂
  exact ⟨s₁ + s₂, by omega, nSteps_bind_eq hs₁ hs₂⟩

private theorem reachPos_trans_reach {c₁ c₂ c₃ : Cfg 19 2}
    (h₁ : ReachPos c₁ c₂) (h₂ : Reach c₂ c₃) : ReachPos c₁ c₃ := by
  obtain ⟨s₁, hs₁p, hs₁⟩ := h₁
  obtain ⟨s₂, hs₂⟩ := h₂
  exact ⟨s₁ + s₂, by omega, nSteps_bind_eq hs₁ hs₂⟩

private theorem reachPos_to_reach {c₁ c₂ : Cfg 19 2} (h : ReachPos c₁ c₂) : Reach c₁ c₂ := by
  obtain ⟨s, _, hs⟩ := h
  exact ⟨s, hs⟩

/-! ### Single-State Scanning Lemmas -/

private theorem scanL_q13_1 (k : ℕ) (L R : ListBlank (Fin 2)) :
    Reach ⟨11, mkL (ones k L) R⟩ ⟨11, mkL L (zeros k R)⟩ := by
  induction k generalizing R with
  | zero => exact reach_refl _
  | succ k ih =>
    rw [ones_succ, mkL_cons, zeros_succ_right]
    exact reach_trans (reach_one (stepL (q := 11) (q' := 11) (a := 1) (b := 0) rfl _ _))
      (ih (R.cons 0))

private theorem scanL_q1_1 (k : ℕ) (L R : ListBlank (Fin 2)) :
    Reach ⟨1, mkL (ones k L) R⟩ ⟨1, mkL L (zeros k R)⟩ := by
  induction k generalizing R with
  | zero => exact reach_refl _
  | succ k ih =>
    rw [ones_succ, mkL_cons, zeros_succ_right]
    exact reach_trans (reach_one (stepL (q := 1) (q' := 1) (a := 1) (b := 0) rfl _ _))
      (ih (R.cons 0))

private theorem scanL_q5_1 (k : ℕ) (L R : ListBlank (Fin 2)) :
    Reach ⟨4, mkL (ones k L) R⟩ ⟨4, mkL L (zeros k R)⟩ := by
  induction k generalizing R with
  | zero => exact reach_refl _
  | succ k ih =>
    rw [ones_succ, mkL_cons, zeros_succ_right]
    exact reach_trans (reach_one (stepL (q := 4) (q' := 4) (a := 1) (b := 0) rfl _ _))
      (ih (R.cons 0))

private theorem scanL_q11_1 (k : ℕ) (L R : ListBlank (Fin 2)) :
    Reach ⟨9, mkL (ones k L) R⟩ ⟨9, mkL L (ones k R)⟩ := by
  induction k generalizing R with
  | zero => exact reach_refl _
  | succ k ih =>
    rw [ones_succ, mkL_cons, ones_succ']
    exact reach_trans (reach_one (stepL (q := 9) (q' := 9) (a := 1) (b := 1) rfl _ _))
      (ih (R.cons 1))

private theorem scanL_q0_1 (k : ℕ) (L R : ListBlank (Fin 2)) :
    Reach ⟨0, mkL (ones k L) R⟩ ⟨0, mkL L (ones k R)⟩ := by
  induction k generalizing R with
  | zero => exact reach_refl _
  | succ k ih =>
    rw [ones_succ, mkL_cons, ones_succ']
    exact reach_trans (reach_one (stepL (q := 0) (q' := 0) (a := 1) (b := 1) rfl _ _))
      (ih (R.cons 1))

private theorem scanR_q6_0 (k : ℕ) (L R : ListBlank (Fin 2)) :
    Reach ⟨5, Tape.mk' L (zeros k R)⟩ ⟨5, Tape.mk' (ones k L) R⟩ := by
  induction k generalizing L with
  | zero => exact reach_refl _
  | succ k ih =>
    rw [zeros_succ, mk'_cons, ones_succ']
    exact reach_trans (reach_one (stepR (q := 5) (q' := 5) (a := 0) (b := 1) rfl _ _))
      (ih (L.cons 1))

private theorem scanR_q7_1 (k : ℕ) (L R : ListBlank (Fin 2)) :
    Reach ⟨6, Tape.mk' L (ones k R)⟩ ⟨6, Tape.mk' (ones k L) R⟩ := by
  induction k generalizing L with
  | zero => exact reach_refl _
  | succ k ih =>
    rw [ones_succ, mk'_cons, ones_succ']
    exact reach_trans (reach_one (stepR (q := 6) (q' := 6) (a := 1) (b := 1) rfl _ _))
      (ih (L.cons 1))

private theorem scanR_q15_1 (k : ℕ) (L R : ListBlank (Fin 2)) :
    Reach ⟨15, Tape.mk' L (ones k R)⟩ ⟨15, Tape.mk' (ones k L) R⟩ := by
  induction k generalizing L with
  | zero => exact reach_refl _
  | succ k ih =>
    rw [ones_succ, mk'_cons, ones_succ']
    exact reach_trans (reach_one (stepR (q := 15) (q' := 15) (a := 1) (b := 1) rfl _ _))
      (ih (L.cons 1))

/-! ### 14-State Single-Zero-Safe Primality Kernel -/

def entryCfg (p : ℕ) (L R : ListBlank (Fin 2)) : Cfg 19 2 :=
  ⟨12, ⟨1, L.cons 0, ones p (R.cons 0)⟩⟩

def haltCfg (L R : ListBlank (Fin 2)) : Cfg 19 2 :=
  ⟨14, ⟨0, ((L.cons 0).cons 0).cons 1, R⟩⟩

private def stage3Cfg (a b r : ℕ) (L R : ListBlank (Fin 2)) : Cfg 19 2 :=
  ⟨2, Tape.mk' (ones b ((ones a (L.cons 0)).cons 0)) (ones r (R.cons 0))⟩

private def kernelCfg (u v m q : ℕ) (L R : ListBlank (Fin 2)) : Cfg 19 2 :=
  ⟨10, ⟨0, ones u (L.cons 0), zeros v (ones m ((ones q (R.cons 0)).cons 0))⟩⟩

def primeExitCfg (p : ℕ) (L R : ListBlank (Fin 2)) : Cfg 19 2 :=
  ⟨12, Tape.mk' ((ones p ((L.cons 0).cons 0)).cons 0) R⟩

def compExitCfg (p : ℕ) (L R : ListBlank (Fin 2)) : Cfg 19 2 :=
  ⟨15, ⟨0, ones (p + 1) (L.cons 0), R⟩⟩

theorem entry_p1_halts (L R : ListBlank (Fin 2)) :
    nSteps goldbach19 2 (entryCfg 1 L R) = some (haltCfg L R) ∧
      step goldbach19 (haltCfg L R) = none := by
  constructor
  · have h1 := stepR (q := 12) (q' := 13) (a := 1) (b := 0) rfl (L.cons 0) ((R.cons 0).cons 1)
    rw [mk'_cons] at h1
    have h2 := stepR (q := 13) (q' := 14) (a := 1) (b := 1) rfl ((L.cons 0).cons 0) (R.cons 0)
    rw [mk'_cons] at h2
    exact nSteps_bind_eq (step_one h1) (step_one h2)
  · rfl

private theorem entry_to_stage3 (p' : ℕ) (L R : ListBlank (Fin 2)) :
    ReachPos (entryCfg (p' + 2) L R) (stage3Cfg 0 2 p' L R) := by
  have h1 := stepR (q := 12) (q' := 13) (a := 1) (b := 0) rfl (L.cons 0)
    (((ones p' (R.cons 0)).cons 1).cons 1)
  rw [mk'_cons] at h1
  have h2 := stepR (q := 13) (q' := 14) (a := 1) (b := 1) rfl ((L.cons 0).cons 0)
    ((ones p' (R.cons 0)).cons 1)
  rw [mk'_cons] at h2
  have h3 := stepR (q := 14) (q' := 2) (a := 1) (b := 1) rfl (((L.cons 0).cons 0).cons 1)
    (ones p' (R.cons 0))
  exact reachPos_trans (reachPos_one h1) (reachPos_trans (reachPos_one h2) (reachPos_one h3))

private theorem stage3_prime_exit (p : ℕ) (L R : ListBlank (Fin 2)) :
    ReachPos (stage3Cfg 0 p 0 L R) (primeExitCfg p L R) := by
  unfold stage3Cfg primeExitCfg
  rw [ones_zero, ones_zero, mk'_cons]
  exact reachPos_one (stepR (q := 2) (q' := 12) (a := 0) (b := 0) rfl _ _)

private theorem stage3_enter_kernel (a b r' : ℕ) (L R : ListBlank (Fin 2)) :
    ReachPos (stage3Cfg a (b + 2) (r' + 1) L R) (kernelCfg 0 (a + b + 1) 1 r' L R) := by
  let L0 := (ones a (L.cons 0)).cons 0
  let R0 := ones r' (R.cons 0)
  have h1 : step goldbach19 (stage3Cfg a (b + 2) (r' + 1) L R) =
      some ⟨3, ⟨1, ones (b + 1) L0, R0.cons 0⟩⟩ := by
    unfold stage3Cfg
    rw [ones_succ r', mk'_cons]
    have hs := stepL (q := 2) (q' := 3) (a := 1) (b := 0) rfl (ones (b + 2) L0) R0
    rw [ones_succ (b + 1), mkL_cons] at hs
    exact hs
  have h2 : step goldbach19 ⟨3, ⟨1, ones (b + 1) L0, R0.cons 0⟩⟩ =
      some ⟨11, mkL (ones (b + 1) L0) ((R0.cons 0).cons 1)⟩ :=
    stepL (q := 3) (q' := 11) (a := 1) (b := 1) rfl _ _
  have h3 := scanL_q13_1 (b + 1) L0 ((R0.cons 0).cons 1)
  have h4 : step goldbach19 ⟨11, mkL L0 (zeros (b + 1) ((R0.cons 0).cons 1))⟩ =
      some ⟨1, mkL (ones a (L.cons 0)) ((zeros (b + 1) ((R0.cons 0).cons 1)).cons 0)⟩ := by
    dsimp only [L0]
    rw [mkL_cons]
    exact stepL (q := 11) (q' := 1) (a := 0) (b := 0) rfl _ _
  have h5 := scanL_q1_1 a (L.cons 0) ((zeros (b + 1) ((R0.cons 0).cons 1)).cons 0)
  have hS : zeros a ((zeros (b + 1) ((R0.cons 0).cons 1)).cons 0) =
      (zeros (a + b + 1) ((R0.cons 0).cons 1)).cons 0 := by
    rw [← zeros_succ (b + 1), ← zeros_add, show a + (b + 2) = (a + b + 1) + 1 by omega, zeros_succ]
  have h6 : step goldbach19
        ⟨1, mkL (L.cons 0) (zeros a ((zeros (b + 1) ((R0.cons 0).cons 1)).cons 0))⟩ =
      some (kernelCfg 0 (a + b + 1) 1 r' L R) := by
    rw [mkL_cons, hS]
    have hs := stepR (q := 1) (q' := 10) (a := 0) (b := 0) rfl L
      ((zeros (a + b + 1) ((R0.cons 0).cons 1)).cons 0)
    rw [mk'_cons] at hs
    exact hs
  exact reachPos_trans_reach (reachPos_one h1)
    (reach_trans (reach_one h2) (reach_trans h3
      (reach_trans (reach_one h4) (reach_trans h5 (reach_one h6)))))

private theorem kernel_sweep_q_succ (u v m q' : ℕ) (L R : ListBlank (Fin 2)) :
    ReachPos (kernelCfg u v (m + 1) (q' + 1) L R)
      ⟨4, mkL (ones v ((ones u (L.cons 0)).cons 0))
        (ones (m + 2) ((ones q' (R.cons 0)).cons 0))⟩ := by
  let Lu := (ones u (L.cons 0)).cons 0
  let Rq := (ones q' (R.cons 0)).cons 0
  let Rq1 := ((ones q' (R.cons 0)).cons 1).cons 0
  have h1 : step goldbach19 (kernelCfg u v (m + 1) (q' + 1) L R) =
      some ⟨5, Tape.mk' Lu (zeros v ((ones m Rq1).cons 1))⟩ :=
    stepR (q := 10) (q' := 5) (a := 0) (b := 0) rfl _ _
  have h2 := scanR_q6_0 v Lu ((ones m Rq1).cons 1)
  have h3 : step goldbach19 ⟨5, Tape.mk' (ones v Lu) ((ones m Rq1).cons 1)⟩ =
      some ⟨6, Tape.mk' ((ones v Lu).cons 0) (ones m Rq1)⟩ := by
    rw [mk'_cons]
    exact stepR (q := 5) (q' := 6) (a := 1) (b := 0) rfl _ _
  have h4 := scanR_q7_1 m ((ones v Lu).cons 0) Rq1
  have h5 : step goldbach19 ⟨6, Tape.mk' (ones m ((ones v Lu).cons 0)) Rq1⟩ =
      some ⟨7, ⟨1, (ones m ((ones v Lu).cons 0)).cons 1, ones q' (R.cons 0)⟩⟩ := by
    dsimp only [Rq1]
    rw [mk'_cons]
    have hs := stepR (q := 6) (q' := 7) (a := 0) (b := 1) rfl
      (ones m ((ones v Lu).cons 0)) ((ones q' (R.cons 0)).cons 1)
    rw [mk'_cons] at hs
    exact hs
  have h6 : step goldbach19
        ⟨7, ⟨1, (ones m ((ones v Lu).cons 0)).cons 1, ones q' (R.cons 0)⟩⟩ =
      some ⟨9, mkL (ones (m + 1) ((ones v Lu).cons 0)) Rq⟩ :=
    stepL (q := 7) (q' := 9) (a := 1) (b := 0) rfl _ _
  have h7 := scanL_q11_1 (m + 1) ((ones v Lu).cons 0) Rq
  have h8 : step goldbach19 ⟨9, mkL ((ones v Lu).cons 0) (ones (m + 1) Rq)⟩ =
      some ⟨4, mkL (ones v Lu) (ones (m + 2) Rq)⟩ := by
    rw [mkL_cons]
    exact stepL (q := 9) (q' := 4) (a := 0) (b := 1) rfl _ _
  exact reachPos_trans_reach (reachPos_one h1)
    (reach_trans h2 (reach_trans (reach_one h3) (reach_trans h4
      (reach_trans (reach_one h5) (reach_trans (reach_one h6)
        (reach_trans h7 (reach_one h8)))))))

private theorem kernel_step_v_succ (u v' m q' : ℕ) (L R : ListBlank (Fin 2)) :
    ReachPos (kernelCfg u (v' + 1) (m + 1) (q' + 1) L R)
      (kernelCfg (u + 1) v' (m + 2) q' L R) := by
  let Rtail := ones (m + 2) ((ones q' (R.cons 0)).cons 0)
  have h1 := kernel_sweep_q_succ u (v' + 1) m q' L R
  have h2 := scanL_q5_1 (v' + 1) ((ones u (L.cons 0)).cons 0) Rtail
  have h3 : step goldbach19 ⟨4, mkL ((ones u (L.cons 0)).cons 0) (zeros (v' + 1) Rtail)⟩ =
      some (kernelCfg (u + 1) v' (m + 2) q' L R) := by
    rw [mkL_cons]
    have hs := stepR (q := 4) (q' := 10) (a := 0) (b := 1) rfl
      (ones u (L.cons 0)) ((zeros v' Rtail).cons 0)
    rw [mk'_cons] at hs
    exact hs
  exact reachPos_trans_reach h1 (reach_trans h2 (reach_one h3))

private theorem kernel_step_v_zero (u m q' : ℕ) (L R : ListBlank (Fin 2)) :
    ReachPos (kernelCfg u 0 (m + 1) (q' + 1) L R)
      (kernelCfg 0 u (m + 2) q' L R) := by
  let Rtail := (ones q' (R.cons 0)).cons 0
  have h1 := kernel_sweep_q_succ u 0 m q' L R
  have h2 : step goldbach19 ⟨4, mkL ((ones u (L.cons 0)).cons 0) (ones (m + 2) Rtail)⟩ =
      some ⟨10, ⟨1, ones (u + 1) (L.cons 0), ones (m + 1) Rtail⟩⟩ := by
    rw [mkL_cons]
    have hs := stepR (q := 4) (q' := 10) (a := 0) (b := 1) rfl
      (ones u (L.cons 0)) ((ones (m + 1) Rtail).cons 1)
    rw [mk'_cons] at hs
    exact hs
  have h3 : step goldbach19 ⟨10, ⟨1, ones (u + 1) (L.cons 0), ones (m + 1) Rtail⟩⟩ =
      some ⟨1, mkL (ones (u + 1) (L.cons 0)) (ones (m + 2) Rtail)⟩ :=
    stepL (q := 10) (q' := 1) (a := 1) (b := 1) rfl _ _
  have h4 := scanL_q1_1 (u + 1) (L.cons 0) (ones (m + 2) Rtail)
  have h5 : step goldbach19 ⟨1, mkL (L.cons 0) (zeros (u + 1) (ones (m + 2) Rtail))⟩ =
      some (kernelCfg 0 u (m + 2) q' L R) := by
    rw [mkL_cons]
    have hs := stepR (q := 1) (q' := 10) (a := 0) (b := 0) rfl
      L ((zeros u (ones (m + 2) Rtail)).cons 0)
    rw [mk'_cons] at hs
    exact hs
  exact reachPos_trans_reach h1
    (reach_trans (reach_one h2) (reach_trans (reach_one h3) (reach_trans h4 (reach_one h5))))

private theorem kernel_sweep_q_zero (u v m : ℕ) (L R : ListBlank (Fin 2)) :
    ReachPos (kernelCfg u v (m + 1) 0 L R)
      ⟨8, mkL (ones v ((ones u (L.cons 0)).cons 0)) (ones (m + 2) (R.cons 0))⟩ := by
  let Lu := (ones u (L.cons 0)).cons 0
  let R00 := (R.cons 0).cons 0
  have h1 : step goldbach19 (kernelCfg u v (m + 1) 0 L R) =
      some ⟨5, Tape.mk' Lu (zeros v ((ones m R00).cons 1))⟩ :=
    stepR (q := 10) (q' := 5) (a := 0) (b := 0) rfl _ _
  have h2 := scanR_q6_0 v Lu ((ones m R00).cons 1)
  have h3 : step goldbach19 ⟨5, Tape.mk' (ones v Lu) ((ones m R00).cons 1)⟩ =
      some ⟨6, Tape.mk' ((ones v Lu).cons 0) (ones m R00)⟩ := by
    rw [mk'_cons]
    exact stepR (q := 5) (q' := 6) (a := 1) (b := 0) rfl _ _
  have h4 := scanR_q7_1 m ((ones v Lu).cons 0) R00
  have h5 : step goldbach19 ⟨6, Tape.mk' (ones m ((ones v Lu).cons 0)) R00⟩ =
      some ⟨7, ⟨0, (ones m ((ones v Lu).cons 0)).cons 1, R⟩⟩ := by
    dsimp only [R00]
    rw [mk'_cons]
    have hs := stepR (q := 6) (q' := 7) (a := 0) (b := 1) rfl
      (ones m ((ones v Lu).cons 0)) (R.cons 0)
    rw [mk'_cons] at hs
    exact hs
  have h6 : step goldbach19 ⟨7, ⟨0, (ones m ((ones v Lu).cons 0)).cons 1, R⟩⟩ =
      some ⟨0, mkL (ones (m + 1) ((ones v Lu).cons 0)) (R.cons 0)⟩ :=
    stepL (q := 7) (q' := 0) (a := 0) (b := 0) rfl _ _
  have h7 := scanL_q0_1 (m + 1) ((ones v Lu).cons 0) (R.cons 0)
  have h8 : step goldbach19 ⟨0, mkL ((ones v Lu).cons 0) (ones (m + 1) (R.cons 0))⟩ =
      some ⟨8, mkL (ones v Lu) (ones (m + 2) (R.cons 0))⟩ := by
    rw [mkL_cons]
    exact stepL (q := 0) (q' := 8) (a := 0) (b := 1) rfl _ _
  exact reachPos_trans_reach (reachPos_one h1)
    (reach_trans h2 (reach_trans (reach_one h3) (reach_trans h4
      (reach_trans (reach_one h5) (reach_trans (reach_one h6)
        (reach_trans h7 (reach_one h8)))))))

private theorem kernel_finish_dvd (u m : ℕ) (L R : ListBlank (Fin 2)) :
    ReachPos (kernelCfg u 0 (m + 1) 0 L R) (compExitCfg (u + m + 2) L R) := by
  have h1 := kernel_sweep_q_zero u 0 m L R
  have h2 : step goldbach19 ⟨8, mkL ((ones u (L.cons 0)).cons 0) (ones (m + 2) (R.cons 0))⟩ =
      some ⟨15, Tape.mk' (ones (u + 1) (L.cons 0)) (ones (m + 2) (R.cons 0))⟩ := by
    rw [mkL_cons]
    exact stepR (q := 8) (q' := 15) (a := 0) (b := 1) rfl _ _
  have h3 := scanR_q15_1 (m + 2) (ones (u + 1) (L.cons 0)) (R.cons 0)
  have hEq : (⟨15, Tape.mk' (ones (m + 2) (ones (u + 1) (L.cons 0))) (R.cons 0)⟩ : Cfg 19 2) =
      compExitCfg (u + m + 2) L R := by
    unfold compExitCfg
    rw [mk'_cons, ← ones_add, show m + 2 + (u + 1) = u + m + 2 + 1 by omega]
  rw [hEq] at h3
  exact reachPos_trans_reach h1 (reach_trans (reach_one h2) h3)

private theorem kernel_finish_not_dvd (u v' m : ℕ) (L R : ListBlank (Fin 2)) :
    ReachPos (kernelCfg u (v' + 1) (m + 1) 0 L R) (stage3Cfg u (v' + 3) m L R) := by
  let Lu := (ones u (L.cons 0)).cons 0
  have h1 := kernel_sweep_q_zero u (v' + 1) m L R
  have h2 : step goldbach19 ⟨8, mkL (ones (v' + 1) Lu) (ones (m + 2) (R.cons 0))⟩ =
      some ⟨13, ⟨1, ones (v' + 1) Lu, (ones m (R.cons 0)).cons 1⟩⟩ := by
    rw [ones_succ v', mkL_cons]
    have hs := stepR (q := 8) (q' := 13) (a := 1) (b := 1) rfl
      (ones v' Lu) (((ones m (R.cons 0)).cons 1).cons 1)
    rw [mk'_cons] at hs
    exact hs
  have h3 : step goldbach19 ⟨13, ⟨1, ones (v' + 1) Lu, (ones m (R.cons 0)).cons 1⟩⟩ =
      some ⟨14, ⟨1, ones (v' + 2) Lu, ones m (R.cons 0)⟩⟩ := by
    have hs := stepR (q := 13) (q' := 14) (a := 1) (b := 1) rfl
      (ones (v' + 1) Lu) ((ones m (R.cons 0)).cons 1)
    rw [mk'_cons] at hs
    exact hs
  have h4 : step goldbach19 ⟨14, ⟨1, ones (v' + 2) Lu, ones m (R.cons 0)⟩⟩ =
      some (stage3Cfg u (v' + 3) m L R) :=
    stepR (q := 14) (q' := 2) (a := 1) (b := 1) rfl _ _
  exact reachPos_trans_reach h1
    (reach_trans (reach_one h2) (reach_trans (reach_one h3) (reach_one h4)))

private theorem not_dvd_of_rem {d k r : ℕ} (hr1 : 0 < r) (hr2 : r < d) :
    ¬ (d ∣ k * d + r) := by
  intro ⟨q, hq⟩
  rcases Nat.lt_or_ge k q with hlt | hge
  · have h1 : d * (k + 1) ≤ d * q := Nat.mul_le_mul_left d hlt
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm d k] at h1
    omega
  · have h2 : d * q ≤ d * k := Nat.mul_le_mul_left d hge
    rw [Nat.mul_comm d k] at h2
    omega

private theorem kernel_loop (q : ℕ) :
    ∀ (u v m k d p : ℕ) (L R : ListBlank (Fin 2)),
      u + v + 1 = d →
      m + 1 = k * d + u + 1 →
      d + (m + 1) + q = p →
      (d ∣ p → ReachPos (kernelCfg u v (m + 1) q L R) (compExitCfg p L R)) ∧
      (¬ d ∣ p →
        ∃ a b : ℕ, a + b = d + 1 ∧ 2 ≤ b ∧ (d + 1 = p → a = 0) ∧
          ReachPos (kernelCfg u v (m + 1) q L R) (stage3Cfg a b (p - (d + 1)) L R)) := by
  induction q with
  | zero =>
    intro u v m k d p L R huv hmod hsum
    cases v with
    | zero =>
      have hp : p = u + m + 2 := by omega
      have hdvd : d ∣ p := by
        refine ⟨k + 2, ?_⟩
        rw [Nat.mul_add, Nat.mul_comm d k]
        omega
      constructor
      · intro _
        rw [hp]
        exact kernel_finish_dvd u m L R
      · intro hndvd
        exact absurd hdvd hndvd
    | succ v' =>
      have hndvd : ¬ d ∣ p := by
        have hpEq : p = (k + 1) * d + (u + 1) := by
          rw [Nat.add_mul, Nat.one_mul]
          omega
        rw [hpEq]
        exact not_dvd_of_rem (by omega) (by omega)
      constructor
      · intro hdvd
        exact absurd hdvd hndvd
      · intro _
        refine ⟨u, v' + 3, by omega, by omega, fun hdp => by omega, ?_⟩
        rw [show p - (d + 1) = m by omega]
        exact kernel_finish_not_dvd u v' m L R
  | succ q' ih =>
    intro u v m k d p L R huv hmod hsum
    cases v with
    | zero =>
      have hstep := kernel_step_v_zero u m q' L R
      have hrec := ih 0 u (m + 1) (k + 1) d p L R (by omega)
        (by rw [Nat.add_mul, Nat.one_mul]; omega) (by omega)
      constructor
      · intro hdvd
        exact reachPos_trans hstep (hrec.1 hdvd)
      · intro hndvd
        obtain ⟨a, b, hab, hb, hzero, hreach⟩ := hrec.2 hndvd
        exact ⟨a, b, hab, hb, hzero, reachPos_trans hstep hreach⟩
    | succ v' =>
      have hstep := kernel_step_v_succ u v' m q' L R
      have hrec := ih (u + 1) v' (m + 1) k d p L R (by omega) (by omega) (by omega)
      constructor
      · intro hdvd
        exact reachPos_trans hstep (hrec.1 hdvd)
      · intro hndvd
        obtain ⟨a, b, hab, hb, hzero, hreach⟩ := hrec.2 hndvd
        exact ⟨a, b, hab, hb, hzero, reachPos_trans hstep hreach⟩

private theorem stage3_loop (r : ℕ) :
    ∀ (a b d p : ℕ) (L R : ListBlank (Fin 2)),
      a + b = d →
      2 ≤ b →
      d + r = p →
      (r = 0 → a = 0) →
      (NoFactorFrom (d - 2) p → ReachPos (stage3Cfg a b r L R) (primeExitCfg p L R)) ∧
      (¬ NoFactorFrom (d - 2) p → ReachPos (stage3Cfg a b r L R) (compExitCfg p L R)) := by
  induction r with
  | zero =>
    intro a b d p L R hab hb hsum hzero
    have ha : a = 0 := hzero rfl
    have hbp : b = p := by omega
    constructor
    · intro _
      rw [ha, hbp]
      exact stage3_prime_exit p L R
    · intro hnf
      exfalso
      exact hnf (fun x hx1 hx2 _ => by omega)
  | succ r' ih =>
    intro a b d p L R hab hb hsum _
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 2 := ⟨b - 2, by omega⟩
    have henter := stage3_enter_kernel a b' r' L R
    have hker := kernel_loop r' 0 (a + b' + 1) 0 0 d p L R (by omega) (by omega) (by omega)
    constructor
    · intro hnf
      have hnd : ¬ d ∣ p := hnf d (by omega) (by omega)
      obtain ⟨a1, b1, hab1, hb1, hzero1, hnext⟩ := hker.2 hnd
      rw [show p - (d + 1) = r' by omega] at hnext
      have hrec := ih a1 b1 (d + 1) p L R hab1 hb1 (by omega) (fun hr0 => hzero1 (by omega))
      have hnf' : NoFactorFrom (d + 1 - 2) p := fun x hx1 hx2 => hnf x (by omega) hx2
      exact reachPos_trans henter (reachPos_trans hnext (hrec.1 hnf'))
    · intro hnf
      by_cases hd : d ∣ p
      · exact reachPos_trans henter (hker.1 hd)
      · obtain ⟨a1, b1, hab1, hb1, hzero1, hnext⟩ := hker.2 hd
        rw [show p - (d + 1) = r' by omega] at hnext
        have hrec := ih a1 b1 (d + 1) p L R hab1 hb1 (by omega) (fun hr0 => hzero1 (by omega))
        have hnf' : ¬ NoFactorFrom (d + 1 - 2) p := by
          intro hall
          apply hnf
          intro x hx1 hx2
          rcases Nat.eq_or_lt_of_le (show d ≤ x by omega) with rfl | hgt
          · exact hd
          · exact hall x (by omega) hx2
        exact reachPos_trans henter (reachPos_trans hnext (hrec.2 hnf'))

theorem kernel_prime {p : ℕ} (hp : IsPrime p) (L R : ListBlank (Fin 2)) :
    ReachPos (entryCfg p L R) (primeExitCfg p L R) := by
  obtain ⟨hp2, hnf⟩ := hp
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 2 := ⟨p - 2, by omega⟩
  have h1 := entry_to_stage3 p' L R
  have h2 := (stage3_loop p' 0 2 2 (p' + 2) L R rfl (by omega) (by omega) (fun _ => rfl)).1 hnf
  exact reachPos_trans h1 h2

theorem kernel_composite {p : ℕ} (hp2 : 2 ≤ p) (hnp : ¬ IsPrime p)
    (L R : ListBlank (Fin 2)) :
    ReachPos (entryCfg p L R) (compExitCfg p L R) := by
  have hnf : ¬ NoFactorFrom 0 p := fun h => hnp ⟨hp2, h⟩
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 2 := ⟨p - 2, by omega⟩
  have h1 := entry_to_stage3 p' L R
  have h2 := (stage3_loop p' 0 2 2 (p' + 2) L R rfl (by omega) (by omega) (fun _ => rfl)).2 hnf
  exact reachPos_trans h1 h2


end GoldbachTM.Kernel19
#print axioms GoldbachTM.Kernel19.kernel_prime
#print axioms GoldbachTM.Kernel19.kernel_composite

-- ===== Join19 =====
namespace GoldbachTM.Join19
open Turing Kernel19 Macro
abbrev B := ListBlank (Fin 2)
def z : B := ListBlank.mk []
@[simp] theorem zn (n : ℕ) : z.nth n = 0 := by simp [z, ListBlank.nth_mk] <;> rfl
@[simp] theorem cn (v : Fin 2) (T : B) (n : ℕ) :
    (T.cons v).nth n = if n=0 then v else T.nth (n-1) := by
  cases n <;> simp [ListBlank.nth_succ]
@[simp] theorem ons (T : B) (n i : ℕ) :
    (ones n T).nth i = if i<n then 1 else T.nth (i-n) := by
  induction n generalizing i with
  | zero => simp [ones]
  | succ n ih => cases i with
    | zero => simp [ones]
    | succ i => simp [ones,ListBlank.nth_succ,ih]

@[simp] theorem z0 : z.cons 0 = z := by
  apply ListBlank.ext
  intro i
  simp

def pair (p q : ℕ) : Macro.Raw 19 := (12, fun i => decide ((0 ≤ i ∧ i ≤ (p:ℤ)) ∨
  ((p:ℤ)+2 ≤ i ∧ i ≤ (p:ℤ)+(q:ℤ)+2)))
def output (q : ℕ) : Macro.Raw 19 := (14,fun i => decide (i = -1 ∨ (1 ≤ i ∧ i ≤ (q:ℤ))))
theorem cells (q : Fin 19) (b : Bool) :
   (if b then (Indexed.format table q).2 else (Indexed.format table q).1) = fixture q b := by
  fin_cases q <;> cases b <;> rfl
theorem step_eq : Indexed.rawStep (Indexed.format table) = Macro.step fixture := by
  funext c
  simp only [Indexed.rawStep,Macro.step,cells]
  rfl
theorem kernel_run {c d : Kernel19.Cfg 19 2} (h : Kernel19.ReachPos c d) :
    Macro.reaches fixture (Indexed.index c) (Indexed.index d) := by
  obtain ⟨n,hn,he⟩ := Indexed.reaches_index table c d h
  rw [step_eq] at he
  exact ⟨n,hn,he⟩

theorem enc_pair (p q : ℕ) :
    Indexed.index (entryCfg p z (ones (q+1) z)) = pair p q := by
  apply Prod.ext; · rfl
  funext i
  cases i with
  | ofNat n => cases n with
    | zero => simp [Indexed.index, Indexed.bit,entryCfg,pair,Tape.nth]
    | succ n =>
      change decide (((ones p ((ones (q+1) z).cons 0)).nth n) = 1) = _
      apply Bool.eq_iff_iff.mpr
      simp only [pair,decide_eq_true_eq,ons,cn,zn]
      split_ifs <;> norm_num <;> omega
  | negSucc n =>
    change decide ((z.cons 0).nth n = 1) = _
    simp [pair] <;> omega

theorem left_to_right (p q : ℕ) :
    primeExitCfg p z (ones (q+1) z) = entryCfg q (ones p z) z := by
  simp [primeExitCfg,entryCfg,ones,Tape.mk',ListBlank.head_cons,ListBlank.tail_cons]


theorem leftComposite_in (P Q : ℕ) : Indexed.index (compExitCfg (P+2) z (ones (Q+3) z)) = (focus (15:Fin 19) ((P:ℤ) + 3) ({ x : ℤ | ((0) ≤ x ∧ x ≤ ((P:ℤ) + 2)) ∨ (((P:ℤ) + 4) ≤ x ∧ x ≤ ((P:ℤ) + (Q:ℤ) + 6)) } : Set ℤ)) := by
  apply Prod.ext; · rfl
  funext i
  cases i with
  | ofNat m => cases m with
    | zero =>
      change decide ((0 : Fin 2) = 1) = _
      apply Bool.eq_iff_iff.mpr
      simp only [focus,output,Set.mem_ofPred_eq,decide_eq_true_eq,ons,cn,zn] <;> (try split_ifs) <;> norm_num <;> omega
    | succ n =>
      change decide (((ones (Q+3) z).nth n : Fin 2) = 1) = _
      apply Bool.eq_iff_iff.mpr
      simp only [focus,output,Set.mem_ofPred_eq,decide_eq_true_eq,ons,cn,zn] <;> (try split_ifs) <;> norm_num <;> omega
  | negSucc n =>
    change decide (((ones (P+3) (z.cons 0)).nth n : Fin 2) = 1) = _
    apply Bool.eq_iff_iff.mpr
    simp only [focus,output,Set.mem_ofPred_eq,decide_eq_true_eq,ons,cn,zn] <;> (try split_ifs) <;> norm_num <;> omega

theorem leftComposite_out (P Q : ℕ) : (focus (12:Fin 19) (0) ({ x : ℤ | ((0) ≤ x ∧ x ≤ ((P:ℤ) + 1)) ∨ (((P:ℤ) + 3) ≤ x ∧ x ≤ ((P:ℤ) + (Q:ℤ) + 6)) } : Set ℤ)) = pair (P+1) (Q+3) := by
  apply Prod.ext; · rfl
  funext i
  apply Bool.eq_iff_iff.mpr
  simp [focus,pair] <;> omega

theorem rightComposite_in (P Q : ℕ) : Indexed.index (compExitCfg (Q+2) (ones (P+2) z) z) = (focus (15:Fin 19) ((P:ℤ) + (Q:ℤ) + 7) ({ x : ℤ | ((1) ≤ x ∧ x ≤ ((P:ℤ) + 2)) ∨ (((P:ℤ) + 4) ≤ x ∧ x ≤ ((P:ℤ) + (Q:ℤ) + 6)) } : Set ℤ)) := by
  apply Prod.ext; · rfl
  funext i
  cases i with
  | ofNat m => cases m with
    | zero =>
      change decide ((0 : Fin 2) = 1) = _
      apply Bool.eq_iff_iff.mpr
      simp only [focus,output,Set.mem_ofPred_eq,decide_eq_true_eq,ons,cn,zn] <;> (try split_ifs) <;> norm_num <;> omega
    | succ n =>
      change decide (((z).nth n : Fin 2) = 1) = _
      apply Bool.eq_iff_iff.mpr
      simp only [focus,output,Set.mem_ofPred_eq,decide_eq_true_eq,ons,cn,zn] <;> (try split_ifs) <;> norm_num <;> omega
  | negSucc n =>
    change decide (((ones (Q+3) ((ones (P+2) z).cons 0)).nth n : Fin 2) = 1) = _
    apply Bool.eq_iff_iff.mpr
    simp only [focus,output,Set.mem_ofPred_eq,decide_eq_true_eq,ons,cn,zn] <;> (try split_ifs) <;> norm_num <;> omega

theorem rightComposite_out (P Q : ℕ) : (focus (12:Fin 19) (1) ({ x : ℤ | ((1) ≤ x ∧ x ≤ ((P:ℤ) + 2)) ∨ (((P:ℤ) + 4) ≤ x ∧ x ≤ ((P:ℤ) + (Q:ℤ) + 7)) } : Set ℤ)) = pair (P+1) (Q+3) := by
  apply Prod.ext; · rfl
  funext i
  apply Bool.eq_iff_iff.mpr
  simp [focus,pair] <;> omega

theorem bothPrime_in (P Q : ℕ) : Indexed.index (primeExitCfg (Q+2) (ones (P+2) z) z) = (focus (12:Fin 19) ((P:ℤ) + (Q:ℤ) + 8) ({ x : ℤ | ((1) ≤ x ∧ x ≤ ((P:ℤ) + 2)) ∨ (((P:ℤ) + 5) ≤ x ∧ x ≤ ((P:ℤ) + (Q:ℤ) + 6)) } : Set ℤ)) := by
  apply Prod.ext; · rfl
  funext i
  cases i with
  | ofNat m => cases m with
    | zero =>
      change decide ((0 : Fin 2) = 1) = _
      apply Bool.eq_iff_iff.mpr
      simp only [focus,output,Set.mem_ofPred_eq,decide_eq_true_eq,ons,cn,zn] <;> (try split_ifs) <;> norm_num <;> omega
    | succ n =>
      change decide (((z).nth n : Fin 2) = 1) = _
      apply Bool.eq_iff_iff.mpr
      simp only [focus,output,Set.mem_ofPred_eq,decide_eq_true_eq,ons,cn,zn] <;> (try split_ifs) <;> norm_num <;> omega
  | negSucc n =>
    change decide ((((ones (Q+2) (((ones (P+2) z).cons 0).cons 0)).cons 0).nth n : Fin 2) = 1) = _
    apply Bool.eq_iff_iff.mpr
    simp only [focus,output,Set.mem_ofPred_eq,decide_eq_true_eq,ons,cn,zn] <;> (try split_ifs) <;> norm_num <;> omega

theorem bothPrime_out (P Q : ℕ) : (focus (12:Fin 19) (1) ({ x : ℤ | ((1) ≤ x ∧ x ≤ ((P:ℤ) + (Q:ℤ) + 5)) ∨ (((P:ℤ) + (Q:ℤ) + 7) ≤ x ∧ x ≤ ((P:ℤ) + (Q:ℤ) + 9)) } : Set ℤ)) = pair (P+Q+4) 2 := by
  apply Prod.ext; · rfl
  funext i
  apply Bool.eq_iff_iff.mpr
  simp [focus,pair] <;> omega

theorem finalHalt_in (Q : ℕ) : Indexed.index (haltCfg z (ones (Q+1) z)) = output (Q+1) := by
  apply Prod.ext; · rfl
  funext i
  cases i with
  | ofNat m => cases m with
    | zero =>
      change decide ((0 : Fin 2) = 1) = _
      apply Bool.eq_iff_iff.mpr
      simp only [focus,output,Set.mem_ofPred_eq,decide_eq_true_eq,ons,cn,zn] <;> (try split_ifs) <;> norm_num <;> omega
    | succ n =>
      change decide (((ones (Q+1) z).nth n : Fin 2) = 1) = _
      apply Bool.eq_iff_iff.mpr
      simp only [focus,output,Set.mem_ofPred_eq,decide_eq_true_eq,ons,cn,zn] <;> (try split_ifs) <;> norm_num <;> omega
  | negSucc n =>
    change decide (((((z.cons 0).cons 0).cons 1).nth n : Fin 2) = 1) = _
    apply Bool.eq_iff_iff.mpr
    simp only [focus,output,Set.mem_ofPred_eq,decide_eq_true_eq,ons,cn,zn] <;> (try split_ifs) <;> norm_num <;> omega
end GoldbachTM.Join19

-- ===== Boot19 =====
namespace GoldbachTM.Join19
open Macro Set Kernel19
theorem initial_boot : reaches fixture ((0:Fin 19),fun _ : ℤ => false) (pair 2 2) := by
  let t0 : Set ℤ := (∅ : Set ℤ)
  let t1 : Set ℤ := ({x : ℤ | ((0:ℤ) ≤ x ∧ x ≤ (0:ℤ))} : Set ℤ)
  let t2 : Set ℤ := ({x : ℤ | ((-1:ℤ) ≤ x ∧ x ≤ (0:ℤ))} : Set ℤ)
  let t3 : Set ℤ := ({x : ℤ | ((-1:ℤ) ≤ x ∧ x ≤ (1:ℤ))} : Set ℤ)
  let t4 : Set ℤ := ({x : ℤ | ((0:ℤ) ≤ x ∧ x ≤ (1:ℤ))} : Set ℤ)
  let t5 : Set ℤ := ({x : ℤ | ((-2:ℤ) ≤ x ∧ x ≤ (-2:ℤ)) ∨ ((0:ℤ) ≤ x ∧ x ≤ (1:ℤ))} : Set ℤ)
  let t6 : Set ℤ := ({x : ℤ | ((-2:ℤ) ≤ x ∧ x ≤ (1:ℤ))} : Set ℤ)
  let t7 : Set ℤ := ({x : ℤ | ((0:ℤ) ≤ x ∧ x ≤ (1:ℤ)) ∨ ((3:ℤ) ≤ x ∧ x ≤ (3:ℤ))} : Set ℤ)
  let t8 : Set ℤ := ({x : ℤ | ((0:ℤ) ≤ x ∧ x ≤ (1:ℤ)) ∨ ((3:ℤ) ≤ x ∧ x ≤ (4:ℤ))} : Set ℤ)
  let t9 : Set ℤ := ({x : ℤ | ((-1:ℤ) ≤ x ∧ x ≤ (1:ℤ)) ∨ ((3:ℤ) ≤ x ∧ x ≤ (4:ℤ))} : Set ℤ)
  let t10 : Set ℤ := ({x : ℤ | ((-2:ℤ) ≤ x ∧ x ≤ (1:ℤ)) ∨ ((3:ℤ) ≤ x ∧ x ≤ (4:ℤ))} : Set ℤ)
  let t11 : Set ℤ := ({x : ℤ | ((-2:ℤ) ≤ x ∧ x ≤ (4:ℤ))} : Set ℤ)
  let t12 : Set ℤ := ({x : ℤ | ((-2:ℤ) ≤ x ∧ x ≤ (0:ℤ)) ∨ ((3:ℤ) ≤ x ∧ x ≤ (4:ℤ))} : Set ℤ)
  let t13 : Set ℤ := ({x : ℤ | ((-2:ℤ) ≤ x ∧ x ≤ (0:ℤ)) ∨ ((2:ℤ) ≤ x ∧ x ≤ (4:ℤ))} : Set ℤ)
  let t14 : Set ℤ := ({x : ℤ | ((-1:ℤ) ≤ x ∧ x ≤ (0:ℤ)) ∨ ((2:ℤ) ≤ x ∧ x ≤ (4:ℤ))} : Set ℤ)
  let t15 : Set ℤ := ({x : ℤ | ((-3:ℤ) ≤ x ∧ x ≤ (-3:ℤ)) ∨ ((-1:ℤ) ≤ x ∧ x ≤ (0:ℤ)) ∨ ((2:ℤ) ≤ x ∧ x ≤ (4:ℤ))} : Set ℤ)
  let t16 : Set ℤ := ({x : ℤ | ((-3:ℤ) ≤ x ∧ x ≤ (0:ℤ)) ∨ ((2:ℤ) ≤ x ∧ x ≤ (4:ℤ))} : Set ℤ)
  have a0 : reaches fixture (focus (0:Fin 19) (0:ℤ) t0) (focus (8:Fin 19) (-1:ℤ) t1) := by
    have g := tick fixture 0 8 (0:ℤ) t0 t1 false true false (by decide) (by norm_num [t0]) (by intro x; simp [t0,t1] <;> omega)
    exact g
  have a1 : walk fixture (focus (8:Fin 19) (-1:ℤ) t1) (focus (15:Fin 19) (0:ℤ) t2) := by
    have g := tick fixture 8 15 (-1:ℤ) t1 t2 false true true (by decide) (by norm_num [t1]) (by intro x; simp [t1,t2] <;> omega)
    exact reaches_walk g
  have a2 : walk fixture (focus (15:Fin 19) (0:ℤ) t2) (focus (15:Fin 19) (1:ℤ) t2) := by
    have g := tick fixture 15 15 (0:ℤ) t2 t2 true true true (by decide) (by norm_num [t2]) (by intro x; simp [t2] <;> omega)
    exact reaches_walk g
  have a3 : walk fixture (focus (15:Fin 19) (1:ℤ) t2) (focus (16:Fin 19) (2:ℤ) t3) := by
    have g := tick fixture 15 16 (1:ℤ) t2 t3 false true true (by decide) (by norm_num [t2]) (by intro x; simp [t2,t3] <;> omega)
    exact reaches_walk g
  have a4 : walk fixture (focus (16:Fin 19) (2:ℤ) t3) (focus (17:Fin 19) (1:ℤ) t3) := by
    have g := tick fixture 16 17 (2:ℤ) t3 t3 false false false (by decide) (by norm_num [t3]) (by intro x; simp [t3] <;> omega)
    exact reaches_walk g
  have a5 : walk fixture (focus (17:Fin 19) (1:ℤ) t3) (focus (17:Fin 19) (0:ℤ) t3) := by
    have g := tick fixture 17 17 (1:ℤ) t3 t3 true true false (by decide) (by norm_num [t3]) (by intro x; simp [t3] <;> omega)
    exact reaches_walk g
  have a6 : walk fixture (focus (17:Fin 19) (0:ℤ) t3) (focus (17:Fin 19) (-1:ℤ) t3) := by
    have g := tick fixture 17 17 (0:ℤ) t3 t3 true true false (by decide) (by norm_num [t3]) (by intro x; simp [t3] <;> omega)
    exact reaches_walk g
  have a7 : walk fixture (focus (17:Fin 19) (-1:ℤ) t3) (focus (17:Fin 19) (-2:ℤ) t3) := by
    have g := tick fixture 17 17 (-1:ℤ) t3 t3 true true false (by decide) (by norm_num [t3]) (by intro x; simp [t3] <;> omega)
    exact reaches_walk g
  have a8 : walk fixture (focus (17:Fin 19) (-2:ℤ) t3) (focus (2:Fin 19) (-1:ℤ) t3) := by
    have g := tick fixture 17 2 (-2:ℤ) t3 t3 false false true (by decide) (by norm_num [t3]) (by intro x; simp [t3] <;> omega)
    exact reaches_walk g
  have a9 : walk fixture (focus (2:Fin 19) (-1:ℤ) t3) (focus (3:Fin 19) (-2:ℤ) t4) := by
    have g := tick fixture 2 3 (-1:ℤ) t3 t4 true false false (by decide) (by norm_num [t3]) (by intro x; simp [t3,t4] <;> omega)
    exact reaches_walk g
  have a10 : walk fixture (focus (3:Fin 19) (-2:ℤ) t4) (focus (15:Fin 19) (-1:ℤ) t5) := by
    have g := tick fixture 3 15 (-2:ℤ) t4 t5 false true true (by decide) (by norm_num [t4]) (by intro x; simp [t4,t5] <;> omega)
    exact reaches_walk g
  have a11 : walk fixture (focus (15:Fin 19) (-1:ℤ) t5) (focus (16:Fin 19) (0:ℤ) t6) := by
    have g := tick fixture 15 16 (-1:ℤ) t5 t6 false true true (by decide) (by norm_num [t5]) (by intro x; simp [t5,t6] <;> omega)
    exact reaches_walk g
  have a12 : walk fixture (focus (16:Fin 19) (0:ℤ) t6) (focus (18:Fin 19) (-1:ℤ) t6) := by
    have g := tick fixture 16 18 (0:ℤ) t6 t6 true true false (by decide) (by norm_num [t6]) (by intro x; simp [t6] <;> omega)
    exact reaches_walk g
  have a13 : walk fixture (focus (18:Fin 19) (-1:ℤ) t6) (focus (12:Fin 19) (-2:ℤ) t5) := by
    have g := tick fixture 18 12 (-1:ℤ) t6 t5 true false false (by decide) (by norm_num [t6]) (by intro x; simp [t6,t5] <;> omega)
    exact reaches_walk g
  have a14 : walk fixture (focus (12:Fin 19) (-2:ℤ) t5) (focus (13:Fin 19) (-1:ℤ) t4) := by
    have g := tick fixture 12 13 (-2:ℤ) t5 t4 true false true (by decide) (by norm_num [t5]) (by intro x; simp [t5,t4] <;> omega)
    exact reaches_walk g
  have a15 : walk fixture (focus (13:Fin 19) (-1:ℤ) t4) (focus (16:Fin 19) (-2:ℤ) t3) := by
    have g := tick fixture 13 16 (-1:ℤ) t4 t3 false true false (by decide) (by norm_num [t4]) (by intro x; simp [t4,t3] <;> omega)
    exact reaches_walk g
  have a16 : walk fixture (focus (16:Fin 19) (-2:ℤ) t3) (focus (17:Fin 19) (-3:ℤ) t3) := by
    have g := tick fixture 16 17 (-2:ℤ) t3 t3 false false false (by decide) (by norm_num [t3]) (by intro x; simp [t3] <;> omega)
    exact reaches_walk g
  have a17 : walk fixture (focus (17:Fin 19) (-3:ℤ) t3) (focus (2:Fin 19) (-2:ℤ) t3) := by
    have g := tick fixture 17 2 (-3:ℤ) t3 t3 false false true (by decide) (by norm_num [t3]) (by intro x; simp [t3] <;> omega)
    exact reaches_walk g
  have a18 : walk fixture (focus (2:Fin 19) (-2:ℤ) t3) (focus (12:Fin 19) (-1:ℤ) t3) := by
    have g := tick fixture 2 12 (-2:ℤ) t3 t3 false false true (by decide) (by norm_num [t3]) (by intro x; simp [t3] <;> omega)
    exact reaches_walk g
  have a19 : walk fixture (focus (12:Fin 19) (-1:ℤ) t3) (focus (13:Fin 19) (0:ℤ) t4) := by
    have g := tick fixture 12 13 (-1:ℤ) t3 t4 true false true (by decide) (by norm_num [t3]) (by intro x; simp [t3,t4] <;> omega)
    exact reaches_walk g
  have a20 : walk fixture (focus (13:Fin 19) (0:ℤ) t4) (focus (14:Fin 19) (1:ℤ) t4) := by
    have g := tick fixture 13 14 (0:ℤ) t4 t4 true true true (by decide) (by norm_num [t4]) (by intro x; simp [t4] <;> omega)
    exact reaches_walk g
  have a21 : walk fixture (focus (14:Fin 19) (1:ℤ) t4) (focus (2:Fin 19) (2:ℤ) t4) := by
    have g := tick fixture 14 2 (1:ℤ) t4 t4 true true true (by decide) (by norm_num [t4]) (by intro x; simp [t4] <;> omega)
    exact reaches_walk g
  have a22 : walk fixture (focus (2:Fin 19) (2:ℤ) t4) (focus (12:Fin 19) (3:ℤ) t4) := by
    have g := tick fixture 2 12 (2:ℤ) t4 t4 false false true (by decide) (by norm_num [t4]) (by intro x; simp [t4] <;> omega)
    exact reaches_walk g
  have a23 : walk fixture (focus (12:Fin 19) (3:ℤ) t4) (focus (13:Fin 19) (4:ℤ) t7) := by
    have g := tick fixture 12 13 (3:ℤ) t4 t7 false true true (by decide) (by norm_num [t4]) (by intro x; simp [t4,t7] <;> omega)
    exact reaches_walk g
  have a24 : walk fixture (focus (13:Fin 19) (4:ℤ) t7) (focus (16:Fin 19) (3:ℤ) t8) := by
    have g := tick fixture 13 16 (4:ℤ) t7 t8 false true false (by decide) (by norm_num [t7]) (by intro x; simp [t7,t8] <;> omega)
    exact reaches_walk g
  have a25 : walk fixture (focus (16:Fin 19) (3:ℤ) t8) (focus (18:Fin 19) (2:ℤ) t8) := by
    have g := tick fixture 16 18 (3:ℤ) t8 t8 true true false (by decide) (by norm_num [t8]) (by intro x; simp [t8] <;> omega)
    exact reaches_walk g
  have a26 : walk fixture (focus (18:Fin 19) (2:ℤ) t8) (focus (0:Fin 19) (1:ℤ) t8) := by
    have g := tick fixture 18 0 (2:ℤ) t8 t8 false false false (by decide) (by norm_num [t8]) (by intro x; simp [t8] <;> omega)
    exact reaches_walk g
  have a27 : walk fixture (focus (0:Fin 19) (1:ℤ) t8) (focus (0:Fin 19) (0:ℤ) t8) := by
    have g := tick fixture 0 0 (1:ℤ) t8 t8 true true false (by decide) (by norm_num [t8]) (by intro x; simp [t8] <;> omega)
    exact reaches_walk g
  have a28 : walk fixture (focus (0:Fin 19) (0:ℤ) t8) (focus (0:Fin 19) (-1:ℤ) t8) := by
    have g := tick fixture 0 0 (0:ℤ) t8 t8 true true false (by decide) (by norm_num [t8]) (by intro x; simp [t8] <;> omega)
    exact reaches_walk g
  have a29 : walk fixture (focus (0:Fin 19) (-1:ℤ) t8) (focus (8:Fin 19) (-2:ℤ) t9) := by
    have g := tick fixture 0 8 (-1:ℤ) t8 t9 false true false (by decide) (by norm_num [t8]) (by intro x; simp [t8,t9] <;> omega)
    exact reaches_walk g
  have a30 : walk fixture (focus (8:Fin 19) (-2:ℤ) t9) (focus (15:Fin 19) (-1:ℤ) t10) := by
    have g := tick fixture 8 15 (-2:ℤ) t9 t10 false true true (by decide) (by norm_num [t9]) (by intro x; simp [t9,t10] <;> omega)
    exact reaches_walk g
  have a31 : walk fixture (focus (15:Fin 19) (-1:ℤ) t10) (focus (15:Fin 19) (0:ℤ) t10) := by
    have g := tick fixture 15 15 (-1:ℤ) t10 t10 true true true (by decide) (by norm_num [t10]) (by intro x; simp [t10] <;> omega)
    exact reaches_walk g
  have a32 : walk fixture (focus (15:Fin 19) (0:ℤ) t10) (focus (15:Fin 19) (1:ℤ) t10) := by
    have g := tick fixture 15 15 (0:ℤ) t10 t10 true true true (by decide) (by norm_num [t10]) (by intro x; simp [t10] <;> omega)
    exact reaches_walk g
  have a33 : walk fixture (focus (15:Fin 19) (1:ℤ) t10) (focus (15:Fin 19) (2:ℤ) t10) := by
    have g := tick fixture 15 15 (1:ℤ) t10 t10 true true true (by decide) (by norm_num [t10]) (by intro x; simp [t10] <;> omega)
    exact reaches_walk g
  have a34 : walk fixture (focus (15:Fin 19) (2:ℤ) t10) (focus (16:Fin 19) (3:ℤ) t11) := by
    have g := tick fixture 15 16 (2:ℤ) t10 t11 false true true (by decide) (by norm_num [t10]) (by intro x; simp [t10,t11] <;> omega)
    exact reaches_walk g
  have a35 : walk fixture (focus (16:Fin 19) (3:ℤ) t11) (focus (18:Fin 19) (2:ℤ) t11) := by
    have g := tick fixture 16 18 (3:ℤ) t11 t11 true true false (by decide) (by norm_num [t11]) (by intro x; simp [t11] <;> omega)
    exact reaches_walk g
  have a36 : walk fixture (focus (18:Fin 19) (2:ℤ) t11) (focus (12:Fin 19) (1:ℤ) t10) := by
    have g := tick fixture 18 12 (2:ℤ) t11 t10 true false false (by decide) (by norm_num [t11]) (by intro x; simp [t11,t10] <;> omega)
    exact reaches_walk g
  have a37 : walk fixture (focus (12:Fin 19) (1:ℤ) t10) (focus (13:Fin 19) (2:ℤ) t12) := by
    have g := tick fixture 12 13 (1:ℤ) t10 t12 true false true (by decide) (by norm_num [t10]) (by intro x; simp [t10,t12] <;> omega)
    exact reaches_walk g
  have a38 : walk fixture (focus (13:Fin 19) (2:ℤ) t12) (focus (16:Fin 19) (1:ℤ) t13) := by
    have g := tick fixture 13 16 (2:ℤ) t12 t13 false true false (by decide) (by norm_num [t12]) (by intro x; simp [t12,t13] <;> omega)
    exact reaches_walk g
  have a39 : walk fixture (focus (16:Fin 19) (1:ℤ) t13) (focus (17:Fin 19) (0:ℤ) t13) := by
    have g := tick fixture 16 17 (1:ℤ) t13 t13 false false false (by decide) (by norm_num [t13]) (by intro x; simp [t13] <;> omega)
    exact reaches_walk g
  have a40 : walk fixture (focus (17:Fin 19) (0:ℤ) t13) (focus (17:Fin 19) (-1:ℤ) t13) := by
    have g := tick fixture 17 17 (0:ℤ) t13 t13 true true false (by decide) (by norm_num [t13]) (by intro x; simp [t13] <;> omega)
    exact reaches_walk g
  have a41 : walk fixture (focus (17:Fin 19) (-1:ℤ) t13) (focus (17:Fin 19) (-2:ℤ) t13) := by
    have g := tick fixture 17 17 (-1:ℤ) t13 t13 true true false (by decide) (by norm_num [t13]) (by intro x; simp [t13] <;> omega)
    exact reaches_walk g
  have a42 : walk fixture (focus (17:Fin 19) (-2:ℤ) t13) (focus (17:Fin 19) (-3:ℤ) t13) := by
    have g := tick fixture 17 17 (-2:ℤ) t13 t13 true true false (by decide) (by norm_num [t13]) (by intro x; simp [t13] <;> omega)
    exact reaches_walk g
  have a43 : walk fixture (focus (17:Fin 19) (-3:ℤ) t13) (focus (2:Fin 19) (-2:ℤ) t13) := by
    have g := tick fixture 17 2 (-3:ℤ) t13 t13 false false true (by decide) (by norm_num [t13]) (by intro x; simp [t13] <;> omega)
    exact reaches_walk g
  have a44 : walk fixture (focus (2:Fin 19) (-2:ℤ) t13) (focus (3:Fin 19) (-3:ℤ) t14) := by
    have g := tick fixture 2 3 (-2:ℤ) t13 t14 true false false (by decide) (by norm_num [t13]) (by intro x; simp [t13,t14] <;> omega)
    exact reaches_walk g
  have a45 : walk fixture (focus (3:Fin 19) (-3:ℤ) t14) (focus (15:Fin 19) (-2:ℤ) t15) := by
    have g := tick fixture 3 15 (-3:ℤ) t14 t15 false true true (by decide) (by norm_num [t14]) (by intro x; simp [t14,t15] <;> omega)
    exact reaches_walk g
  have a46 : walk fixture (focus (15:Fin 19) (-2:ℤ) t15) (focus (16:Fin 19) (-1:ℤ) t16) := by
    have g := tick fixture 15 16 (-2:ℤ) t15 t16 false true true (by decide) (by norm_num [t15]) (by intro x; simp [t15,t16] <;> omega)
    exact reaches_walk g
  have a47 : walk fixture (focus (16:Fin 19) (-1:ℤ) t16) (focus (18:Fin 19) (-2:ℤ) t16) := by
    have g := tick fixture 16 18 (-1:ℤ) t16 t16 true true false (by decide) (by norm_num [t16]) (by intro x; simp [t16] <;> omega)
    exact reaches_walk g
  have a48 : walk fixture (focus (18:Fin 19) (-2:ℤ) t16) (focus (12:Fin 19) (-3:ℤ) t15) := by
    have g := tick fixture 18 12 (-2:ℤ) t16 t15 true false false (by decide) (by norm_num [t16]) (by intro x; simp [t16,t15] <;> omega)
    exact reaches_walk g
  have a49 : walk fixture (focus (12:Fin 19) (-3:ℤ) t15) (focus (13:Fin 19) (-2:ℤ) t14) := by
    have g := tick fixture 12 13 (-3:ℤ) t15 t14 true false true (by decide) (by norm_num [t15]) (by intro x; simp [t15,t14] <;> omega)
    exact reaches_walk g
  have a50 : walk fixture (focus (13:Fin 19) (-2:ℤ) t14) (focus (16:Fin 19) (-3:ℤ) t13) := by
    have g := tick fixture 13 16 (-2:ℤ) t14 t13 false true false (by decide) (by norm_num [t14]) (by intro x; simp [t14,t13] <;> omega)
    exact reaches_walk g
  have a51 : walk fixture (focus (16:Fin 19) (-3:ℤ) t13) (focus (17:Fin 19) (-4:ℤ) t13) := by
    have g := tick fixture 16 17 (-3:ℤ) t13 t13 false false false (by decide) (by norm_num [t13]) (by intro x; simp [t13] <;> omega)
    exact reaches_walk g
  have a52 : walk fixture (focus (17:Fin 19) (-4:ℤ) t13) (focus (2:Fin 19) (-3:ℤ) t13) := by
    have g := tick fixture 17 2 (-4:ℤ) t13 t13 false false true (by decide) (by norm_num [t13]) (by intro x; simp [t13] <;> omega)
    exact reaches_walk g
  have a53 : walk fixture (focus (2:Fin 19) (-3:ℤ) t13) (focus (12:Fin 19) (-2:ℤ) t13) := by
    have g := tick fixture 2 12 (-3:ℤ) t13 t13 false false true (by decide) (by norm_num [t13]) (by intro x; simp [t13] <;> omega)
    exact reaches_walk g
  have h0 : (focus (0:Fin 19) (0:ℤ) t0) = ((0:Fin 19),fun _ : ℤ => false) := by
    apply Prod.ext; · rfl
    funext i; simp [focus,t0]
  have h1 : (focus (12:Fin 19) (-2:ℤ) t13) = pair 2 2 := by
    apply Prod.ext; · rfl
    funext i; apply Bool.eq_iff_iff.mpr; simp [focus,pair,t13] <;> omega
  rw [←h0,←h1]
  exact reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (reaches_trans_walk (a0) a1) a2) a3) a4) a5) a6) a7) a8) a9) a10) a11) a12) a13) a14) a15) a16) a17) a18) a19) a20) a21) a22) a23) a24) a25) a26) a27) a28) a29) a30) a31) a32) a33) a34) a35) a36) a37) a38) a39) a40) a41) a42) a43) a44) a45) a46) a47) a48) a49) a50) a51) a52) a53
end GoldbachTM.Join19
#print axioms GoldbachTM.Join19.initial_boot

-- ===== Full19 =====
namespace GoldbachTM.Join19
open Macro Kernel19
private theorem cat {a b c : Macro.Raw 19} (f : reaches fixture a b) (g : reaches fixture b c) :
    reaches fixture a c := by
  obtain ⟨n,_,hn⟩ := g; exact reaches_trans_walk f ⟨n,hn⟩

theorem full_pair (p q : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    (p.Prime ∧ q.Prime → reaches fixture (pair p q) (pair (p+q) 2)) ∧
    (¬ (p.Prime ∧ q.Prime) → reaches fixture (pair p q) (pair (p-1) (q+1))) := by
  obtain ⟨P,rfl⟩ : ∃ P : ℕ,p=P+2 := ⟨p-2,by omega⟩
  obtain ⟨Q,rfl⟩ : ∃ Q : ℕ,q=Q+2 := ⟨q-2,by omega⟩
  have first (h : (P+2).Prime) : reaches fixture (pair (P+2) (Q+2))
       (Indexed.index (entryCfg (Q+2) (ones (P+2) z) z)) := by
    have g := kernel_run (kernel_prime ((isPrime_iff _).2 h) z (ones (Q+3) z))
    rw [left_to_right,enc_pair] at g
    exact g
  constructor
  · rintro ⟨a,b⟩
    have g := kernel_run (kernel_prime ((isPrime_iff _).2 b) (ones (P+2) z) z)
    rw [bothPrime_in P Q] at g
    have last := bothPrime P Q
    rw [bothPrime_out] at last
    rw [show P+2+(Q+2)=P+Q+4 by omega]
    exact cat (cat (first a) g) last
  · intro h
    by_cases a : (P+2).Prime
    · have b : ¬ IsPrime (Q+2) := fun z => h ⟨a,(isPrime_iff _).1 z⟩
      have g := kernel_run (kernel_composite hq b (ones (P+2) z) z)
      rw [rightComposite_in P Q] at g
      have last := rightComposite P Q
      rw [rightComposite_out] at last
      exact cat (cat (first a) g) last
    · have g := kernel_run (kernel_composite hp (fun z => a ((isPrime_iff _).1 z)) z (ones (Q+3) z))
      rw [leftComposite_in P Q] at g
      have last := leftComposite P Q
      rw [leftComposite_out] at last
      have hstart : Indexed.index (entryCfg (P+2) z (ones (Q+3) z)) = pair (P+2) (Q+2) := enc_pair _ _
      rw [hstart] at g
      exact cat g last

theorem stops_on_one (q : ℕ) : reaches fixture (pair 1 q) (output (q+1)) := by
  have g := kernel_run (show Kernel19.ReachPos (entryCfg 1 z (ones (q+1) z)) (haltCfg z (ones (q+1) z)) from
    ⟨2,by decide,(entry_p1_halts z (ones (q+1) z)).1⟩)
  rwa [enc_pair,finalHalt_in] at g
theorem output_is_final (n : ℕ) : Macro.step fixture (output n) = none := by
  simp [Macro.step,output,fixture] <;> rfl
theorem universal19 : reaches fixture ((0:Fin 19),fun _ : ℤ => false) (pair 2 2) ∧
    (∀ p q, 2 ≤ p → 2 ≤ q →
      (p.Prime ∧ q.Prime → reaches fixture (pair p q) (pair (p+q) 2)) ∧
      (¬(p.Prime ∧ q.Prime) → reaches fixture (pair p q) (pair (p-1) (q+1)))) ∧
    (∀ q, 2 ≤ q → reaches fixture (pair 1 q) (output (q+1))) ∧
    (∀ n, Macro.step fixture (output n) = none) :=
  ⟨initial_boot,full_pair,fun q _ => stops_on_one q,output_is_final⟩
end GoldbachTM.Join19
#print axioms GoldbachTM.Join19.universal19

-- ===== Exact19 =====
namespace GoldbachTM
/-- The official frozen Goldbach18 statement, with precisely its state parameter 18 replaced by 19. This is not a proof of the 18-state problem. -/
theorem exact19 :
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
  ∃ (M : Machine 19) (entry stop : Fin 19),
    entry ≠ stop ∧
    reaches M (blank (0 : Fin 19)) (pair entry 2 2) ∧
    pairRules M entry ∧
    (∀ q : ℕ, 2 ≤ q → reaches M (pair entry 1 q) (output stop (q + 1))) ∧
    ∀ n : ℕ, step M (output stop n) = none := by

  let M : Indexed.RTab 19 := fun q => (Macro.fixture q false,Macro.fixture q true)
  have hh : Indexed.rawStep M = Macro.step Macro.fixture := by
    funext c
    cases h : c.2 0 <;> simp [Indexed.rawStep,Macro.step,M,h,Macro.delta] <;> rfl
  let R := fun (c d : Macro.Raw 19) =>
    ∃ n : ℕ, 0 < n ∧ Macro.steps (Indexed.rawStep M) c n = some d
  have hr {c d : Macro.Raw 19} (g : Macro.reaches Macro.fixture c d) : R c d := by
    change ∃ n : ℕ, 0 < n ∧ Macro.steps (Indexed.rawStep M) c n = some d
    rw [hh]
    exact g
  refine ⟨M,12,14,by decide,?_,?_,?_,?_⟩
  · exact hr Join19.initial_boot
  · intro p q hp hq
    obtain ⟨a,b⟩ := Join19.full_pair p q hp hq
    exact ⟨fun z => hr (a z),fun z => hr (b z)⟩
  · intro q hq
    exact hr (Join19.stops_on_one q)
  · intro n
    change Indexed.rawStep M (Join19.output n) = none
    rw [hh]
    exact Join19.output_is_final n
end GoldbachTM
#print axioms GoldbachTM.exact19

end SeszfyUpper

-- ===== Sesame7PairCrossingLower =====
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

lemma out_inj {i j : ℕ} (h : out f i = out f j) : i = j := by
  by_contra ne
  have g := congrArg (fun c : Config σ => c.2 (max i j : ℕ)) h
  simp only [out,decide_eq_decide] at g
  omega

/-- Each required successor has at least the current total, even on input pairs
    not encountered from a blank tape. -/
lemma mono_output (g : Rules M s f) {p q m : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q)
    (r : R M (pair s p q) (out f m)) : p+q ≤ m := by
  obtain ⟨n,h⟩ := r
  induction n using Nat.strong_induction_on generalizing p q with
  | ind n ih =>
    by_cases h1 : p = 1
    · subst p
      have := out_inj ((g.unit q hq).r.unique ⟨n,h⟩ (g.halt _) (g.halt _))
      omega
    have go : ∀ a b, 1 ≤ a → 2 ≤ b → Hit M (pair s p q) (pair s a b) → a+b ≤ m := by
      rintro a b ha hb ⟨i,hi,u⟩
      obtain ⟨k,hk,v⟩ := R.after (g.halt _) h u
      exact ih k (by omega) ha hb v
    have u := g.update p q (by omega) hq
    by_cases hn : p.Prime ∧ q.Prime
    · have := go _ _ (by omega : 1 ≤ p+q) le_rfl (u.1 hn)
      omega
    · have := go (p-1) (q+1) (by omega) (by omega) (u.2 hn)
      omega

def goal (s : σ) (b : Bool) (q : ℕ) :=
  if b then pair s (q+2) 2 else pair s 1 (q+1)

lemma decline (g : Rules M s f) {q : ℕ} (h : 2 ≤ q) (c : ¬ q.Prime) :
    R M (pair s 2 q) (out f (q+2)) := by
  have a := (g.update 2 q le_rfl h).2 (fun u => c u.2)
  exact a.r.trans (g.unit (q+1) (by omega)).r

lemma noConflict (g : Rules M s f) {q : ℕ} (hq : 2 ≤ q)
    (a : R M (pair s 2 q) (goal s true q))
    (b : R M (pair s 2 q) (out f (q+2))) : False := by
  obtain ⟨i,hi⟩ := a
  obtain ⟨j,hj⟩ := b
  obtain ⟨k,_,hk⟩ := R.after (g.halt _) hj hi
  have := mono_output g (p:=q+2) (by omega) (q:=2) le_rfl ⟨k,hk⟩
  omega

lemma correct (g : Rules M s f) {q : ℕ} {p : Bool} (hq : 2 ≤ q)
    (a : R M (pair s 2 q) (goal s p q)) : q.Prime ↔ p = true := by
  cases p
  · simp only [Bool.false_eq_true,iff_false]
    intro e
    have r := ((g.update 2 q le_rfl hq).1 ⟨Nat.prime_two,e⟩).r
    rw [Nat.add_comm 2 q] at r
    exact noConflict g hq r (a.trans (g.unit (q+1) (by omega)).r)
  · simp only [iff_true]
    by_contra e
    exact noConflict g hq a (decline g hq e)

lemma tailOfComposite (g : Rules M s f) {q : ℕ} (h : 2 ≤ q) (hc : ¬ q.Prime)
    (r : R M (pair s 2 q) c) :
    R M c (out f (q+2)) := by
  obtain ⟨t,ht⟩ := decline g h hc
  obtain ⟨i,hi⟩ := r
  obtain ⟨k,_,hk⟩ := R.after (g.halt _) ht hi
  exact ⟨k,hk⟩

def inc (j q m : ℕ) := if j = 1 then q+m else q

theorem noPump (g : Rules M s f) {q d : ℕ} (hq : 2 ≤ q) (hd : 0 < d)
    (p : Bool) (j : ℕ) (cop : j = 1 → q.Coprime d)
    (all : ∀ i : ℕ, R M (pair s 2 (q+d*i)) (goal s p (inc j q (d*i)))) : False := by
  have hc : ∀ m, 0 < m → ¬ (q+d*(q*m)).Prime := by
    intro m hm
    apply Nat.not_prime_of_dvd_of_lt _ hq
    · exact Nat.lt_add_of_pos_right (Nat.mul_pos hd (Nat.mul_pos (by omega) hm))
    · exact dvd_add dvd_rfl (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  by_cases h : j = 1
  · cases p with
    | true =>
      have u := all (q*1)
      simp only [inc,h,↓reduceIte] at u
      exact hc 1 (by decide) ((correct g (by omega) u).mpr rfl)
    | false =>
      have hcop := cop h
      obtain ⟨P,lt,pr,eq⟩ := Nat.forall_exists_prime_gt_and_modEq q (by omega) hcop
      obtain ⟨i,hi⟩ := eq.symm.dvd'
      have u := all i
      have e : q+d*i=P := by omega
      simp only [inc,h,↓reduceIte,e] at u
      exact Bool.false_ne_true ((correct g (by omega) u).mp pr)
  · have hh : ∀ m, 0 < m → R M (goal s p q) (out f (q+d*(q*m)+2)) := by
      intro m hm
      have u := all (q*m)
      simp only [inc,h,↓reduceIte] at u
      exact tailOfComposite g (by omega) (hc m hm) u
    have he := out_inj ((hh 1 (by decide)).unique (hh 2 (by decide)) (g.halt _) (g.halt _))
    have hp : 0 < d*q := Nat.mul_pos hd (by omega)
    simp only [← Nat.mul_assoc] at he
    omega

def absAt (c : Config σ) (h : ℤ) : Point σ := ⟨c.1,h,fun i => c.2 (i-h)⟩

@[simp] lemma rel_abs (c : Config σ) (h : ℤ) : rel (absAt c h) = c := by
  simp [rel,absAt]

@[simp] lemma abs_rel (x : Point σ) : absAt (rel x) x.h = x := by
  simp [rel,absAt]

def src (s : σ) (q : ℕ) := absAt (pair s 2 q) 0

lemma src_join {q d n : ℕ} {a : ℤ} (ha : 5 ≤ a) (hb : a+d ≤ (q:ℤ)+4)
    (s : σ) :
    join (a+d) (src s q) (tr d (src s (q+n))) = src s (q+(d+n)) := by
  have h : (0:ℤ) < a+d := by omega
  simp only [join,src,absAt,pair,tr,h,↓reduceIte]
  congr 1
  funext i
  simp only [joinT,sub_zero]
  split <;> simp only [decide_eq_decide] <;> omega

def zone (p : Bool) (q : ℕ) (h x : ℤ) : ℕ :=
  if x ≤ h then 0 else
  if p then
    if x ≤ h+q+3 then 1 else if h+q+7 ≤ x then 2 else (x-h-q-1).toNat
  else
    if x < h+3 then (x-h+2).toNat else if x ≤ h+q+5 then 1 else 2

lemma zone_lt (p : Bool) (q : ℕ) (h x : ℤ) : zone p q h x < 6 := by
  unfold zone
  split_ifs <;> omega

def moved (j : ℕ) (h : ℤ) (m : ℕ) := if j = 0 then h+m else h
def last (s : σ) (p : Bool) (q : ℕ) (h : ℤ) (j n : ℕ) :=
  absAt (goal s p (inc j q n)) (moved j h n)

lemma zone_pair {q : ℕ} {p : Bool} {x y h : ℤ} (lt : x < y) (e : zone p q h x = zone p q h y) :
    (zone p q h x = 0 ∧ y ≤ h) ∨
    (zone p q h x = 1 ∧ (if p then h < x ∧ y ≤ h+q+3 else h+3 ≤ x ∧ y ≤ h+q+5)) ∨
    (zone p q h x = 2 ∧ (if p then h+q+7 ≤ x else h+q+5 < x)) := by
  cases p <;> simp only [zone,Bool.false_eq_true,↓reduceIte] at * <;> split_ifs at * <;> omega

lemma last_join {q d : ℕ} {p : Bool} {a h : ℤ} (dd : 0 < d)
    (e : zone p q h a = zone p q h (a+d)) (s : σ) (n : ℕ) :
    let j := zone p q h a
    join (a+d) (absAt (goal s p q) h) (tr d (last s p q h j n)) =
      last s p q h j (d+n) := by
  dsimp only
  rcases zone_pair (by omega) e with ⟨z,hz⟩ | ⟨z,hz⟩ | ⟨z,hz⟩
  · have hg : ¬ h < a+d := by omega
    rw [z]
    simp only [join,absAt,tr,last,inc,moved,ite_eq_right hg,↓reduceIte,zero_ne_one,Nat.cast_add]
    rw [show h+(n:ℤ)+d = h+(d+n) by omega]
    congr 1
    funext i
    cases p <;> simp only [joinT,goal, pair, Bool.false_eq_true,↓reduceIte] <;>
      split <;> simp only [decide_eq_decide] <;> omega
  · have hg : h < a+d := by cases p <;> simp at hz <;> omega
    rw [z]
    simp only [join,absAt,tr,last,inc,moved,ite_eq_left hg,↓reduceIte,one_ne_zero]
    congr 1
    · cases p <;> rfl
    funext i
    cases p <;> simp only [joinT,goal,pair,Bool.false_eq_true,↓reduceIte] at * <;>
      split <;> simp only [decide_eq_decide] <;> omega
  · have hg : h < a+d := by cases p <;> simp at hz <;> omega
    rw [z]
    simp only [join,absAt,tr,last,inc,moved,ite_eq_left hg, show (2:ℕ) ≠ 1 by decide,
      show (2:ℕ) ≠ 0 by decide,↓reduceIte]
    congr 1
    funext i
    cases p <;> simp only [joinT,goal,pair,Bool.false_eq_true,↓reduceIte] at * <;>
      split <;> simp only [decide_eq_decide] <;> omega

lemma pump {q d : ℕ} {p : Bool} {a h : ℤ} {l : Log σ}
    (ha : 5 ≤ a) (hb : a+d ≤ (q:ℤ)+4) (dd : 0 < d)
    (path : Path M (src s q) l (absAt (goal s p q) h))
    (e : zone p q h a = zone p q h (a+d)) (w : word a l = word (a+d) l) :
    ∀ i : ℕ, ∃ L, Path M (src s (q+d*i)) L (last s p q h (zone p q h a) (d*i)) ∧
      word a L = word a l := by
  intro i
  induction i with
  | zero =>
    refine ⟨l,?_,rfl⟩
    simpa [last,inc,moved] using path
  | succ i ih =>
    obtain ⟨L,H,W⟩ := ih
    have same : synced (a+d) (src s q) (tr d (src s (q+d*i))) := by
      simp only [synced,tr,src,absAt]
      omega
    have eq : word (a+d) l = word (a+d) (shift d L) := by rw [shift_word,W,w]
    obtain ⟨_,t,F,T⟩ := splice (a:=a) (by omega) path (H.translate d) same eq
    rw [src_join ha hb,last_join dd e] at F
    rw [Nat.mul_succ, Nat.add_comm (d*i)]
    exact ⟨t,F,T⟩

/-- A repeated crossing word inside the growing output run forces a common
factor. On either unbounded tail of blanks it is impossible outright. -/
theorem collision {q d : ℕ} {p : Bool} {a h : ℤ} {l : Log σ}
    (g : Rules M s f) (hq : 2 ≤ q) (ha : 5 ≤ a) (hb : a+d ≤ (q:ℤ)+4) (dd : 0 < d)
    (path : Path M (src s q) l (absAt (goal s p q) h))
    (e : zone p q h a = zone p q h (a+d)) (w : word a l = word (a+d) l) :
    zone p q h a = 1 ∧ ¬ q.Coprime d := by
  by_contra bad
  apply noPump g hq dd p (zone p q h a) (fun u => by by_contra hn; exact bad ⟨u,hn⟩)
  intro i
  obtain ⟨t,v,_⟩ := pump ha hb dd path e w i
  exact ⟨t.length,by simpa only [src,last,rel_abs] using v.relative⟩

/-- Cut indices 0,...,q-1 correspond to the physical boundaries 5,...,q+4.
    Zone 0 and zone 2 share code zero. In zone 1 record the minFac block.
    The three possible short-run exceptions each use a single code. -/
def label (q : ℕ) (p : Bool) (h : ℤ) (i : ℕ) : ℕ :=
  let z := zone p q h (5+i)
  if z = 1 then 1+i/q.minFac else if z < 3 then 0 else q/q.minFac+z

lemma small_coprime {q d : ℕ} (hd : 0 < d) (h : d < q.minFac) : q.Coprime d := by
  apply Nat.coprime_of_dvd'
  intro t ht htq htd
  have := Nat.minFac_le_of_dvd ht.two_le htq
  have := Nat.le_of_dvd hd htd
  omega

lemma small_block {i j r : ℕ} (hr : 0 < r) (h : i/r = j/r) : j-i < r := by
  have u := Nat.div_add_mod i r
  rw [h] at u
  have := Nat.div_add_mod j r
  have := Nat.mod_lt j hr
  omega

lemma block_lt {i q : ℕ} (hi : i < q) : i/q.minFac < q/q.minFac := by
  apply Nat.div_lt_of_lt_mul
  rwa [Nat.mul_div_cancel' (Nat.minFac_dvd q)]

theorem distinct {q : ℕ} {p : Bool} {h : ℤ} {l : Log σ}
    (g : Rules M s f) (hq : 2 ≤ q)
    (path : Path M (src s q) l (absAt (goal s p q) h))
    {i j : ℕ} (lt : i < j) (hj : j < q)
    (e : label q p h i = label q p h j)
    (w : word (5+i) l = word (5+j) l) : False := by
  let a : ℤ := 5+i
  let d := j-i
  have hd : 0 < d := by omega
  have hab : a+d = 5+(j:ℤ) := by unfold a d; omega
  have ha : 5 ≤ a := by unfold a; omega
  have hb : a+d ≤ (q:ℤ)+4 := by omega
  have W : word a l = word (a+d) l := by rw [hab]; exact w
  have ss : synced (a+d) (src s q) (tr d (src s q)) := by
    simp only [synced,tr,src,absAt]; omega
  have eq : word (a+d) l = word (a+d) (shift d l) := by rw [shift_word,W]
  have side := (splice (a:=a) (by omega) path (path.translate d) ss eq).1
  simp only [synced,absAt,tr] at side
  have hi := block_lt (show i < q by omega)
  have hj' := block_lt hj
  have hsame : zone p q h a = zone p q h (a+d) := by
    have hz : ∀ x, zone p q h x = 0 ↔ x ≤ h := by
      intro x
      unfold zone
      split_ifs <;> constructor <;> intro hxx <;> first | contradiction | omega
    have he : zone p q h a = 0 ↔ zone p q h (a+d) = 0 := by rw [hz,hz]; omega
    rw [hab] at he ⊢
    unfold a at he ⊢
    unfold label at e
    dsimp only at e
    generalize q / q.minFac = N at hi hj' e
    generalize i / q.minFac = I at hi e
    generalize j / q.minFac = J at hj' e
    split_ifs at e <;> omega
  obtain ⟨hz,hc⟩ := collision g hq ha hb hd path hsame W
  rw [hab] at hsame
  have hz' := hsame.symm.trans hz
  unfold a at hz
  simp only [label,hz,hz',↓reduceIte,Nat.add_right_inj] at e
  exact hc (small_coprime hd (small_block (Nat.minFac_pos _) e))

open Finset

def words (k : ℕ) : ℕ → Finset (List (Fin k))
| 0 => ∅
| m+1 => insert [] ((univ ×ˢ words k m).image fun x => x.1 :: x.2)

lemma words_mem {k m : ℕ} (l : List (Fin k)) (h : l.length < m) : l ∈ words k m := by
  induction m generalizing l with
  | zero => omega
  | succ m ih =>
    cases l with
    | nil => simp [words]
    | cons a l =>
      have hl := ih l (by simp at h; omega)
      simp [words,hl]

lemma words_card (k m : ℕ) : (words k m).card ≤ ∑ i ∈ range m, k^i := by
  induction m with
  | zero => simp [words]
  | succ m ih =>
    have h : (∑ i ∈ range (m+1), k^i) = k * (∑ i ∈ range m, k^i) + 1 := by
      rw [Finset.sum_range_succ',Finset.mul_sum]
      simp [pow_succ']
    rw [h,words]
    apply (card_insert_le _ _).trans
    apply Nat.add_le_add_right
    refine card_image_le.trans ?_
    simpa [card_product] using Nat.mul_le_mul_left k ih

/-- Each ordinary step crosses at most one of the selected cuts. -/
lemma totalWords (q : ℕ) (l : Log σ) :
    (∑ i ∈ range q, (word (5+i) l).length) ≤ l.length := by
  induction l with
  | nil => simp
  | cons e l ih =>
    let D := (range q).filter fun (i : ℕ) => e.1 = 5+(i:ℤ)
    have hd : D.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro i hi j hj
      have h := (mem_filter.mp hi).2
      have u := (mem_filter.mp hj).2
      omega
    have plus (i : ℕ) : (word (5+i) (e::l)).length =
        (word (5+i) l).length + (if e.1 = 5+(i:ℤ) then 1 else 0) := by
      rw [word_cons]; split <;> simp
    simp only [plus,sum_add_distrib,List.length_cons]
    exact Nat.add_le_add ih (by rw [sum_boole]; simpa [D] using hd)

lemma bad_unique {q : ℕ} {p : Bool} {h : ℤ} {i j : ℕ}
    (hi : 3 ≤ zone p q h (5+i)) (_hj : 3 ≤ zone p q h (5+j))
    (e : zone p q h (5+i) = zone p q h (5+j)) : i = j := by
  rcases lt_trichotomy i j with lt|eq|gt
  · have u := zone_pair (by omega : 5+(i:ℤ)<5+j) e
    omega
  · exact eq
  · have u := zone_pair (by omega : 5+(j:ℤ)<5+i) e.symm
    omega

lemma shortCount {k : ℕ} {M : Machine (Fin k)} {s f : Fin k}
    {q : ℕ} {p : Bool} {h : ℤ} {l : Log (Fin k)}
    (g : Rules M s f) (hq : 2 ≤ q)
    (path : Path M (src s q) l (absAt (goal s p q) h)) (m : ℕ) :
    ((range q).filter fun (i : ℕ) => (word (5+i) l).length < m).card ≤
      (q/q.minFac+1) * (∑ i ∈ range m, k^i) + 3 := by
  let z (i : ℕ) := zone p q h (5+i)
  let S := (range q).filter fun (i : ℕ) => (word (5+i) l).length < m
  have A : (S.filter (fun i => z i < 3)).card ≤
      ((range (q/q.minFac+1)) ×ˢ words k m).card := by
    apply Finset.card_le_card_of_injOn (fun i => (label q p h i, word (5+i) l))
    · intro i hi
      obtain ⟨hi,hz⟩ := mem_filter.mp hi
      obtain ⟨hi,hw⟩ := mem_filter.mp hi
      apply mem_product.mpr
      refine ⟨mem_range.mpr ?_,words_mem _ hw⟩
      have b := block_lt (mem_range.mp hi)
      unfold z at hz
      unfold label
      dsimp only
      generalize q/q.minFac = N at b ⊢
      generalize i/q.minFac = I at b ⊢
      split_ifs <;> omega
    · intro i hi j hj he
      have x := mem_range.mp (mem_filter.mp (mem_filter.mp hi).1).1
      have y := mem_range.mp (mem_filter.mp (mem_filter.mp hj).1).1
      obtain ⟨u,v⟩ := Prod.mk.inj he
      exact le_antisymm (le_of_not_gt fun b => distinct g hq path b x u.symm v.symm)
        (le_of_not_gt fun b => distinct g hq path b y u v)
  have B : (S.filter (fun i => ¬ z i < 3)).card ≤ (Finset.Ico 3 6).card := by
    apply Finset.card_le_card_of_injOn z
    · intro i hi
      exact mem_Ico.mpr ⟨le_of_not_gt (mem_filter.mp hi).2,zone_lt _ _ _ _⟩
    · intro i hi j hj e
      exact bad_unique (le_of_not_gt (mem_filter.mp hi).2) (le_of_not_gt (mem_filter.mp hj).2) e
  have AB := Nat.add_le_add A B
  rw [card_filter_add_card_filter_not,card_product,card_range,Nat.card_Ico] at AB
  exact AB.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (words_card k m)) 3)

def cost (k q m : ℕ) : ℕ :=
  (q - (q/q.minFac+1) * (∑ i ∈ range (m+1), k^i) - 3)

theorem mainBound {k : ℕ} {M : Machine (Fin k)} {s f : Fin k}
    {q t : ℕ} {p : Bool}
    (g : Rules M s f) (hq : 2 ≤ q)
    (r : run M (pair s 2 q) t = some (goal s p q)) (m : ℕ) :
    (∑ j ∈ range m, cost k q j) ≤ t := by
  obtain ⟨l,y,path,len,relY⟩ := extract (x:=src s q) (by simpa only [src,rel_abs] using r)
  have P : Path M (src s q) l (absAt (goal s p q) y.h) := by
    rw [← relY,abs_rel]
    exact path
  let w (i : ℕ) := (word (5+i) l).length
  have count (j : ℕ) : cost k q j ≤ ∑ i ∈ range q, if j < w i then 1 else 0 := by
    have short := shortCount g hq P (j+1)
    change ((range q).filter (fun i => w i < j+1)).card ≤ _ at short
    have e := card_filter_add_card_filter_not (s:=range q) (fun i => w i < j+1)
    have hh (i : ℕ) : (¬ w i < j+1) ↔ j < w i := by omega
    simp only [hh,card_range] at e
    rw [sum_boole, Nat.cast_id]
    unfold cost
    omega
  have each (i : ℕ) : (∑ j ∈ range m, if j < w i then 1 else 0) ≤ w i := by
    rw [sum_boole,Nat.cast_id]
    apply le_trans _ (card_range (w i)).le
    apply card_le_card
    intro x hx
    exact mem_range.mpr (mem_filter.mp hx).2
  calc
    _ ≤ ∑ j ∈ range m, ∑ i ∈ range q, if j < w i then 1 else 0 :=
      sum_le_sum (fun j _ => count j)
    _ = _ := Finset.sum_comm
    _ ≤ ∑ i ∈ range q, w i := sum_le_sum (fun i _ => each i)
    _ ≤ l.length := totalWords q l
    _ = _ := len


lemma geom_small {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    (∑ i ∈ range m, k^i) < k^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,pow_succ]
    have := Nat.mul_le_mul_left (k^m) hk
    omega

lemma half_cost {k q m j : ℕ} (hk : 2 ≤ k) (hq : 2 ≤ q) (hj : j < m)
    (hr : 4*k^m+6 ≤ q.minFac) : q ≤ 2*cost k q j := by
  have e := Nat.mul_div_cancel' (Nat.minFac_dvd q)
  have hn : 1 ≤ q/q.minFac := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h),mul_zero] at e
    omega
  have h : (∑ i ∈ range (j+1), k^i) ≤ k^m := (geom_small hk _).le.trans
    (Nat.pow_le_pow_right (by omega) hj)
  have a : (q/q.minFac+1)*(∑ i ∈ range (j+1), k^i) ≤ (q/q.minFac*2)*(k^m) :=
    Nat.mul_le_mul (by omega) h
  have b := Nat.mul_le_mul_right (q/q.minFac) hr
  rw [e] at b
  have endbound : 2*((q/q.minFac+1)*(∑ i ∈ range (j+1), k^i))+6 ≤ q := by
    nlinarith only [hn,a,b]
  unfold cost
  omega

lemma simplified {k q m t : ℕ} (hk : 2 ≤ k) (hq : 2 ≤ q)
    (hr : 4*k^m+6 ≤ q.minFac) (g : (∑ j ∈ range m, cost k q j) ≤ t) :
    m*q ≤ 2*t := by
  have v : (∑ _j ∈ range m, q) ≤ ∑ j ∈ range m, 2 * cost k q j :=
    sum_le_sum (fun _ hj => half_cost hk hq (mem_range.mp hj) hr)
  rw [← mul_sum] at v
  simpa using v.trans (Nat.mul_le_mul_left _ g)

end Sesame7Cuts

theorem Conjectures.Goldbach.Sesame7PairCrossingLower : (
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
∀ (k : ℕ) (M : Machine k) (entry stop : Fin k),
  entry ≠ stop →
  pairRules M entry →
  (∀ q : ℕ, 2 ≤ q → reaches M (pair entry 1 q) (output stop (q + 1))) →
  (∀ n : ℕ, step M (output stop n) = none) →
  ∀ q t : ℕ, 2 ≤ q →
  run M (pair entry 2 q) t =
    some (if q.Prime then pair entry (q+2) 2 else pair entry 1 (q+1)) →
  ∀ m : ℕ,
    (∑ j ∈ Finset.range m, (q - (q/q.minFac + 1) *
      (∑ i ∈ Finset.range (j+1), k^i) - 3)) ≤ t ∧
    (2 ≤ k → 4*k^m + 6 ≤ q.minFac → m*q ≤ 2*t)) := by
  dsimp only
  intro k M entry stop hne hr hu hh q t hq h m
  have r : Sesame7Cuts.Rules M entry stop := ⟨hne,hr,hu,hh⟩
  have p : Sesame7Cuts.run M (Sesame7Cuts.pair entry 2 q) t =
      some (Sesame7Cuts.goal entry (decide q.Prime) q) := by
    by_cases hp : q.Prime
    · simp only [hp,↓reduceIte] at h
      simp only [Sesame7Cuts.goal,hp,decide_true,↓reduceIte]
      exact h
    · simp only [hp,↓reduceIte] at h
      simp only [Sesame7Cuts.goal,hp,decide_false,Bool.false_eq_true,↓reduceIte]
      exact h
  have b := Sesame7Cuts.mainBound r hq p m
  exact ⟨b,fun hk hmin => Sesame7Cuts.simplified hk hq hmin b⟩

-- ===== Directional =====
/-!
Direction-sensitive coding of short crossing sequences. Uses the tape/path
semantics of Sesame7 (Discussion #9250, comment 20678728).
-/
namespace Directional
open Sesame7Cuts Finset
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {k : ℕ} {M : Machine (Fin k)} {s f : Fin k}
variable {x y : Point (Fin k)} {l : Log (Fin k)} {b : ℤ}

lemma parity (p : Path M x l y) (a : ℤ) :
    (word a l).length % 2 = 0 ↔ (x.h < a ↔ y.h < a) := by
  induction p with
  | nil => simp
  | @more x m y l e _ ih =>
    rw [word_cons]
    split
    · rename_i h
      have := e.over h
      rw [List.length_cons]
      omega
    · rename_i h
      have := e.away h
      unfold synced at this
      omega

lemma untouched (p : Path M x l y) (hx : x.h < b) (w : word b l = [])
    {i : ℤ} (hi : b ≤ i) : y.t i = x.t i := by
  induction p with
  | nil => rfl
  | @more x m y l e _ ih =>
    rw [word_cons] at w
    split at w
    · contradiction
    · rename_i hn
      exact (ih ((e.away hn).mp hx) w).trans (e.same (by omega))

lemma firstEdge {a : Fin k} {tail : List (Fin k)} (p : Path M x l y)
    (w : word b l = a :: tail) :
    ∃ u v l', synced b x u ∧ Jump M u v ∧ (ed u v).1 = b ∧ v.q = a ∧
      Path M v l' y ∧ word b l' = tail := by
  induction p with
  | nil => simp at w
  | @more x m y l e r ih =>
    rw [word_cons] at w
    split at w
    · rename_i h
      obtain ⟨e1,e2⟩ := List.cons.inj w
      exact ⟨x,m,l,Iff.rfl,e,h,e1,r,e2⟩
    · rename_i hn
      obtain ⟨u,v,l',hs,hrest⟩ := ih w
      exact ⟨u,v,l',(e.away hn).trans hs,hrest⟩

def readSlot (M : Machine (Fin k)) (a : Fin k × Bool) :=
  if a.2 then (M a.1).2 else (M a.1).1

def slots (M : Machine (Fin k)) (d : Bool) : Finset (Fin k × Bool) :=
  univ.filter (fun a => ((readSlot M a).map fun o => o.2.1) = some d)

def signals (M : Machine (Fin k)) (d : Bool) : Finset (Bool × Fin k) :=
  (slots M d).image fun a =>
    let z := (readSlot M a).getD (false,d,a.1)
    (z.1,z.2.2)

lemma memSignals {u : Point (Fin k)} {w d : Bool} {a : Fin k}
    (h : cell M u = some (w,d,a)) : (w,a) ∈ signals M d := by
  let b := (u.q,u.t u.h)
  change readSlot M b = some (w,d,a) at h
  apply mem_image.mpr
  exact ⟨b,by simp [slots,h],by simp [h]⟩

lemma slot_budget (g : Rules M s f) :
    (signals M true).card + (signals M false).card < 2*k := by
  have hd : Disjoint (slots M true) (slots M false) := by
    apply disjoint_left.mpr
    intro a ha hb
    exact Bool.noConfusion (Option.some.inj (((mem_filter.mp ha).2).symm.trans
      (mem_filter.mp hb).2))
  have stop : (M f).1 = none := by
    simpa [step,out] using g.halt 0
  have lt : slots M true ∪ slots M false ⊂ univ := by
    refine ⟨subset_univ _,fun hh => ?_⟩
    have := hh (mem_univ (f,false))
    simp [slots,readSlot,stop] at this
  have h := card_lt_card lt
  rw [card_union_of_disjoint hd,card_univ,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_bool,mul_comm k 2] at h
  exact lt_of_le_of_lt (Nat.add_le_add card_image_le card_image_le) h

lemma budget (g : Rules M s f) :
    (signals M true ×ˢ signals M false).card ≤ k*(k-1) := by
  rw [card_product]
  have h := slot_budget g
  generalize (signals M true).card = a at h ⊢
  generalize (signals M false).card = b at h ⊢
  have calc_bound (n : ℕ) (hs : a + b ≤ 2*n+1) : a*b ≤ (n+1)*n := by
    have t : 4*(a*b) ≤ 4*((n+1)*n)+1 := by
      have hsq := Nat.mul_le_mul hs hs
      rcases le_total a b with hab|hab
      · obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hab
        rw [hj] at hsq ⊢
        nlinarith only [hsq, Nat.zero_le (j*j)]
      · obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hab
        rw [hj] at hsq ⊢
        nlinarith only [hsq, Nat.zero_le (j*j)]
    omega
  have ke : k = (k-1)+1 := by omega
  exact (calc_bound (k-1) (by omega)).trans_eq (congrArg (· * (k-1)) ke.symm)

/-- The last left move at this cut fixes the final bit immediately to its right. -/
lemma codeTwo {a c : Fin k} (p : Path M x l y) (hx : x.h < b)
    (w : word b l = [a,c]) :
    ∃ v : Bool, (v,a) ∈ signals M true ∧ (y.t b,c) ∈ signals M false := by
  obtain ⟨u,m,l',su,e,ec,em,rest,wr⟩ := firstEdge p w
  have lu := su.mp hx
  have o := e.over ec
  have hm : m.h = b := by omega
  obtain ⟨v,d,hc,hs,_⟩ := e
  have hd : d = true := by split at hs <;> first | assumption | omega
  rw [hd,em] at hc
  refine ⟨v,memSignals hc,?_⟩
  obtain ⟨u',m',l'',su',e',ec',em',rest',wr'⟩ := firstEdge rest wr
  have hu' : ¬u'.h < b := fun h => (show ¬m.h < b by omega) (su'.mpr h)
  have o' := e'.over ec'
  have eq : u'.h = b := by omega
  have hm' : m'.h < b := by omega
  obtain ⟨v',d',hc',hs',write⟩ := e'
  have hd' : d' = false := by
    cases d' with
    | false => rfl
    | true => simp only [↓reduceIte] at hs'; omega
  have wbit : y.t b = v' := by
    simp only [untouched rest' hm' wr' le_rfl,write,eq,↓reduceIte]
  rw [hd',em'] at hc'
  rw [wbit]
  exact memSignals hc'

end Directional

-- ===== PrimeCuts =====
/-!
A prime input: distinguish short transcripts even across two different output
zones by reading the symbol written by the last leftward crossing.
-/
namespace Directional
open Sesame7Cuts Finset
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {k q : ℕ} {M : Machine (Fin k)} {s f : Fin k}
variable {l : Log (Fin k)} {h : ℤ} {i j : ℕ}

def cut (i : ℕ) : ℤ := 5 + i
def clean (q : ℕ) (h : ℤ) (i : ℕ) : Prop :=
  cut i ≤ h + q + 2 ∨ h + q + 7 ≤ cut i
instance (q : ℕ) (h : ℤ) (i : ℕ) : Decidable (clean q h i) := by
  unfold clean
  infer_instance

abbrev finish (s : Fin k) (q : ℕ) (h : ℤ) := absAt (goal s true q) h
abbrev countAt (l : Log (Fin k)) (i : ℕ) := (word (cut i) l).length
abbrev Trip (M : Machine (Fin k)) (s : Fin k) (q : ℕ) (h : ℤ) (l : Log (Fin k)) :=
  Path M (src s q) l (finish s q h)

lemma sameZone (g : Rules M s f) (pr : q.Prime) (p : Trip M s q h l)
    (hi : i < q) (hj : j < q) (z : zone true q h (cut i) = zone true q h (cut j))
    (e : word (cut i) l = word (cut j) l) : i = j := by
  have a : i / q.minFac = 0 := Nat.div_eq_of_lt (by rwa [pr.minFac_eq])
  have b : j / q.minFac = 0 := Nat.div_eq_of_lt (by rwa [pr.minFac_eq])
  have lab : label q true h i = label q true h j := by
    unfold cut at z
    simp only [label,z,a,b]
  exact le_antisymm
    (le_of_not_gt fun h => distinct g pr.two_le p h hi lab.symm e.symm)
    (le_of_not_gt fun h => distinct g pr.two_le p h hj lab e)

lemma parAt (p : Trip M s q h l) (i : ℕ) :
    countAt l i % 2 = 0 ↔ h < cut i := by
  have pos : (src s q).h < cut i := by simp only [src,absAt,cut]; omega
  have u := parity p (cut i)
  exact ⟨fun a => (u.mp a).mp pos,fun a => u.mpr ⟨fun _ => a,fun _ => pos⟩⟩

lemma zone_bit (s : Fin k) (cl : clean q h i) (hr : h < cut i) :
    zone true q h (cut i) = if (finish s q h).t (cut i) then 1 else 2 := by
  unfold clean at cl
  simp only [zone,finish,goal,pair,absAt,↓reduceIte,decide_eq_true_eq,Nat.cast_add,Nat.cast_ofNat]
  split_ifs <;> omega

lemma empty_bit (p : Trip M s q h l) (hi : i < q) (a : countAt l i = 0) :
    (finish s q h).t (cut i) = true := by
  have hx : (src s q).h < cut i := by simp only [src,absAt,cut]; omega
  rw [untouched p hx (List.length_eq_zero_iff.mp a) le_rfl]
  simp only [src,absAt,pair,cut,decide_eq_true_eq,Nat.cast_ofNat]
  omega

def group (q : ℕ) (h : ℤ) (l : Log (Fin k)) (n : ℕ) :=
  (range q).filter fun i => clean q h i ∧ countAt l i = n

lemma group_member {n : ℕ} (a : i ∈ group q h l n) :
    i < q ∧ clean q h i ∧ countAt l i = n := by
  simpa only [group,mem_filter,mem_range] using a

lemma zeros (g : Rules M s f) (pr : q.Prime) (p : Trip M s q h l) :
    (group q h l 0).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨ai,ci,ei⟩ := group_member hi
  obtain ⟨aj,cj,ej⟩ := group_member hj
  apply sameZone g pr p ai aj
  · rw [zone_bit s ci ((parAt p i).mp (by omega)),zone_bit s cj ((parAt p j).mp (by omega)),
       empty_bit p ai ei,empty_bit p aj ej]
  · exact (List.length_eq_zero_iff.mp ei).trans (List.length_eq_zero_iff.mp ej).symm

lemma single (p : Trip M s q h l) (a : countAt l i = 1) :
    cut i ≤ h ∧ word (cut i) l = [(word (cut i) l).headD s] := by
  have := parAt p i
  refine ⟨by omega,?_⟩
  obtain ⟨v,w⟩ := List.length_eq_one_iff.mp a
  rw [w]
  rfl

lemma ones (g : Rules M s f) (pr : q.Prime) (p : Trip M s q h l) :
    (group q h l 1).card ≤ k := by
  apply le_trans _ (show (univ : Finset (Fin k)).card ≤ k by simp)
  apply card_le_card_of_injOn fun i => (word (cut i) l).headD s
  · exact fun i _ => mem_univ _
  intro i hi j hj e
  obtain ⟨ai,_,ei⟩ := group_member hi
  obtain ⟨aj,_,ej⟩ := group_member hj
  have xi := single p ei
  have xj := single p ej
  apply sameZone g pr p ai aj
  · simp only [zone,xi.1,xj.1,↓reduceIte]
  · exact xi.2.trans ((congrArg (fun v => [v]) e).trans xj.2.symm)

def decode (a : (Bool × Fin k) × (Bool × Fin k)) := [a.1.2,a.2.2]

lemma hasCode (p : Trip M s q h l) (a : i ∈ group q h l 2) :
    ∃ z ∈ signals M true ×ˢ signals M false,
      word (cut i) l = decode z ∧ (finish s q h).t (cut i) = z.2.1 := by
  have w := (group_member a).2.2
  unfold countAt at w
  have hx : (src s q).h < cut i := by simp only [src,absAt,cut]; omega
  have hh : ∃ x y, word (cut i) l = [x,y] := by
    generalize word (cut i) l = t at w ⊢
    cases t with
    | nil => simp at w
    | cons x t =>
      rw [List.length_cons] at w
      obtain ⟨v,rfl⟩ := List.length_eq_one_iff.mp (show t.length = 1 by omega)
      exact ⟨x,v,rfl⟩
  obtain ⟨x,y,e⟩ := hh
  obtain ⟨v,hv,hw⟩ := codeTwo p hx e
  exact ⟨((v,x),((finish s q h).t (cut i),y)),mem_product.mpr ⟨hv,hw⟩,e,rfl⟩

lemma twos (g : Rules M s f) (pr : q.Prime) (p : Trip M s q h l) :
    (group q h l 2).card ≤ k*(k-1) := by
  have existsCode : ∀ i ∈ group q h l 2, ∃ z ∈ signals M true ×ˢ signals M false,
      word (cut i) l = decode z ∧ (finish s q h).t (cut i) = z.2.1 := fun _ a => hasCode p a
  let _ : Nonempty (Fin k) := ⟨s⟩
  choose! code fits prop using existsCode
  apply le_trans _ (budget g)
  apply card_le_card_of_injOn code fits
  intro i hi j hj e
  obtain ⟨ai,ci,ei⟩ := group_member hi
  obtain ⟨aj,cj,ej⟩ := group_member hj
  apply sameZone g pr p ai aj
  · rw [zone_bit s ci ((parAt p i).mp (by omega)),zone_bit s cj ((parAt p j).mp (by omega)),
       (prop i hi).2,(prop j hj).2,e]
  · rw [(prop i hi).1,(prop j hj).1,e]

end Directional

-- ===== StepBound =====
/-!
Lower bounds for prime inputs. All bounds concern reaching the specified
successor, not the time until the machine halts or the existence of a machine.
-/

namespace Directional
open Sesame7Cuts Finset
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {k q : ℕ} {M : Machine (Fin k)} {s f : Fin k}
variable {l : Log (Fin k)} {h : ℤ} {i : ℕ}

def movedCuts (q : ℕ) (h : ℤ) := min q (h-4).toNat
def exceptCuts (q : ℕ) (h : ℤ) := (range q).filter fun i => ¬ clean q h i
def leftCuts (q : ℕ) (h : ℤ) := (range q).filter fun i => cut i ≤ h

lemma left_bound (q : ℕ) (h : ℤ) : (leftCuts q h).card ≤ movedCuts q h := by
  apply le_trans _ (card_range (movedCuts q h)).le
  apply card_le_card
  intro i hi
  obtain ⟨a,b⟩ := mem_filter.mp hi
  have := mem_range.mp a
  apply mem_range.mpr
  unfold cut at b
  unfold movedCuts
  omega

lemma single_bound (p : Trip M s q h l) :
    (group q h l 1).card ≤ (leftCuts q h).card := by
  apply card_le_card
  intro i hi
  obtain ⟨a,_,b⟩ := group_member hi
  exact mem_filter.mpr ⟨mem_range.mpr a,(single p b).1⟩

lemma exceptions (q : ℕ) (h : ℤ) : (exceptCuts q h).card ≤ 4 := by
  apply le_trans _ (card_range 4).le
  apply card_le_card_of_injOn (fun i => (cut i - h - q - 3).toNat)
  · intro i hi
    have u := (mem_filter.mp hi).2
    unfold clean at u
    apply mem_range.mpr
    dsimp only
    omega
  · intro i hi j hj e
    have u := (mem_filter.mp hi).2
    have v := (mem_filter.mp hj).2
    unfold clean at u v
    unfold cut at u v e
    dsimp only at e
    omega

lemma no_exceptions (q : ℕ) (h : ℤ) (hh : 5 ≤ h) : (exceptCuts q h).card = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro i hi
  obtain ⟨a,b⟩ := mem_filter.mp hi
  have := mem_range.mp a
  unfold clean cut at b
  omega

lemma charge (p : Trip M s q h l) :
    4*q ≤ (∑ i ∈ range q, countAt l i) + (leftCuts q h).card +
        4 * (exceptCuts q h).card + 4 * (group q h l 0).card +
        2 * (group q h l 1).card + 2 * (group q h l 2).card := by
  have unit (i : ℕ) : 4 ≤ countAt l i + (if cut i ≤ h then 1 else 0) +
      4 * (if ¬clean q h i then 1 else 0) +
      4 * (if clean q h i ∧ countAt l i = 0 then 1 else 0) +
      2 * (if clean q h i ∧ countAt l i = 1 then 1 else 0) +
      2 * (if clean q h i ∧ countAt l i = 2 then 1 else 0) := by
    have hp := parAt p i
    by_cases c : clean q h i
    · simp only [c,true_and,not_true_eq_false,↓reduceIte]
      split_ifs <;> omega
    · simp only [c,false_and,not_false_eq_true,↓reduceIte]
      omega
  have tot := sum_le_sum (s := range q) (fun i _ => unit i)
  simp only [sum_const,card_range,smul_eq_mul,sum_add_distrib,← mul_sum,
    sum_boole,Nat.cast_id] at tot
  rw [mul_comm 4 q]
  exact tot

lemma outside (p : Trip M s q h l) (hh : 5 ≤ h) :
    (∑ i ∈ range q, countAt l i) + 2*(movedCuts q h + 6) ≤ l.length := by
  let d := (h - (q:ℤ) - 4).toNat
  let a := movedCuts q h + 6
  let top := h + (q:ℤ) + 6
  have top0 : (src s q).t top = false := by
    simp only [src,absAt,pair,top,decide_eq_false_iff_not,Nat.cast_ofNat]
    omega
  have top1 : (finish s q h).t top = true := by
    simp only [finish,goal,absAt,pair,top,↓reduceIte,decide_eq_true_eq,Nat.cast_add,Nat.cast_ofNat]
    omega
  have extra (i : ℕ) (hi : i ∈ range a) : 2 ≤ countAt l (q + d + i) := by
    have hl : h < cut (q + d + i) := by unfold d cut; omega
    have hr : cut (q + d + i) ≤ top := by
      have hf := mem_range.mp hi
      unfold a movedCuts at hf
      unfold top d cut
      omega
    have ev := (parAt p _).mpr hl
    have ne : countAt l (q + d + i) ≠ 0 := by
      intro z
      have hx : (src s q).h < cut (q + d + i) := by simp only [src,absAt]; omega
      have same := untouched p hx (List.length_eq_zero_iff.mp z) hr
      rw [top0,top1] at same
      contradiction
    omega
  have ext := sum_le_sum (s := range a) extra
  simp only [sum_const,card_range,smul_eq_mul] at ext
  have all : (∑ i ∈ range (q+d+a), countAt l i) ≤ l.length := totalWords _ _
  rw [sum_range_add,sum_range_add] at all
  change (∑ i ∈ range q, countAt l i) + 2*a ≤ l.length
  rw [mul_comm 2 a]
  omega

theorem primeTrip (g : Rules M s f) (pr : q.Prime) (p : Trip M s q h l) :
    4*q ≤ l.length + 2*(k*(k-1)) + max 20 (k-8) := by
  have hh := charge p
  have hz := zeros g pr p
  have ho := ones g pr p
  have ht := twos g pr p
  have hl := left_bound q h
  have hs := single_bound p
  by_cases finalHead : 5 ≤ h
  · have out := outside p finalHead
    have exc := no_exceptions q h finalHead
    omega
  · have l0 : movedCuts q h = 0 := by unfold movedCuts; omega
    have exc := exceptions q h
    have all : (∑ i ∈ range q, countAt l i) ≤ l.length := totalWords q l
    omega

theorem primeRun (g : Rules M s f) (pr : q.Prime) {t : ℕ}
    (r : run M (pair s 2 q) t = some (pair s (q+2) 2)) :
    4*q ≤ t + 2*(k*(k-1)) + max 20 (k-8) := by
  obtain ⟨l,y,path,len,relY⟩ := extract (x:=src s q) (by simpa only [src,rel_abs] using r)
  have p : Trip M s q y.h l := by
    change Path M (src s q) l (absAt (pair s (q+2) 2) y.h)
    rw [← relY,abs_rel]
    exact path
  rw [← len]
  exact primeTrip g pr p

theorem example1009 {M : Machine (Fin 18)} {s f : Fin 18} (g : Rules M s f)
    {t : ℕ} (r : run M (pair s 2 1009) t = some (pair s 1011 2)) : 3404 ≤ t := by
  have b := primeRun (q:=1009) g (by norm_num) r
  omega

#print axioms primeRun
#print axioms example1009
end Directional

-- ===== Capacity =====
/-!
A local version. Discard the written bit on the *first* crossing. It is only
the final bit left by the *last* crossing that is needed to decode the zone.
-/

namespace Directional
open Sesame7Cuts Finset
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {k q : ℕ} {M : Machine (Fin k)} {s f : Fin k}
variable {l : Log (Fin k)} {h : ℤ}

def rightStates (M : Machine (Fin k)) : Finset (Fin k) :=
  (signals M true).image Prod.snd

def capacity (M : Machine (Fin k)) : ℕ :=
  (rightStates M).card * (signals M false).card

lemma cap_bound (g : Rules M s f) : capacity M ≤ k*(k-1) := by
  have b := budget g
  rw [card_product] at b
  exact (Nat.mul_le_mul_right _ (show (rightStates M).card ≤ (signals M true).card from
    card_image_le)).trans b

lemma two_capacity (g : Rules M s f) (pr : q.Prime) (p : Trip M s q h l) :
    (group q h l 2).card ≤ capacity M := by
  have ex : ∀ i ∈ group q h l 2, ∃ z ∈ signals M true ×ˢ signals M false,
      word (cut i) l = decode z ∧ (finish s q h).t (cut i) = z.2.1 := fun _ a => hasCode p a
  let _ : Nonempty (Fin k) := ⟨s⟩
  choose! code fits prop using ex
  change _ ≤ (rightStates M).card * (signals M false).card
  rw [← card_product]
  apply card_le_card_of_injOn (fun i => ((code i).1.2,(code i).2))
  · intro i hi
    obtain ⟨a,b⟩ := mem_product.mp (fits i hi)
    exact mem_product.mpr ⟨mem_image_of_mem Prod.snd a,b⟩
  intro i hi j hj e
  obtain ⟨a,b⟩ := Prod.mk.inj e
  obtain ⟨ai,ci,ei⟩ := group_member hi
  obtain ⟨aj,cj,ej⟩ := group_member hj
  apply sameZone g pr p ai aj
  · rw [zone_bit s ci ((parAt p i).mp (by omega)),zone_bit s cj ((parAt p j).mp (by omega)),
       (prop i hi).2,(prop j hj).2,b]
  · rw [(prop i hi).1,(prop j hj).1]
    unfold decode
    rw [a,b]

def often (q : ℕ) (l : Log (Fin k)) (m : ℕ) :=
  (range q).filter fun i => m ≤ countAt l i

lemma split_counts (p : Trip M s q h l) (m : ℕ) (ok : m = 3 ∨ (m = 4 ∧ h ≤ 4)) :
    q ≤ (often q l m).card + (exceptCuts q h).card +
      (group q h l 0).card + (group q h l 1).card + (group q h l 2).card := by
  have unit (i : ℕ) : 1 ≤ (if m ≤ countAt l i then 1 else 0) +
      (if ¬ clean q h i then 1 else 0) +
      (if clean q h i ∧ countAt l i = 0 then 1 else 0) +
      (if clean q h i ∧ countAt l i = 1 then 1 else 0) +
      (if clean q h i ∧ countAt l i = 2 then 1 else 0) := by
    have hp := parAt p i
    unfold cut at hp
    by_cases c : clean q h i
    · simp only [c,true_and,not_true_eq_false,↓reduceIte]
      split_ifs <;> omega
    · simp only [c,false_and,not_false_eq_true,↓reduceIte]
      omega
  have t := sum_le_sum (s := range q) (fun i _ => unit i)
  simp only [sum_const,card_range,smul_eq_mul,mul_one,sum_add_distrib,sum_boole,Nat.cast_id] at t
  exact t

theorem repeated (g : Rules M s f) (pr : q.Prime) (p : Trip M s q h l) :
    q ≤ (often q l 3).card + capacity M + 1 + max k 4 ∧
    (h ≤ 4 → q ≤ (often q l 4).card + capacity M + 5) := by
  have he := exceptions q h
  have hz := zeros g pr p
  have ho := ones g pr p
  have ht := two_capacity g pr p
  have hs := single_bound p
  have hl := left_bound q h
  have low (hh : h ≤ 4) : movedCuts q h = 0 := by unfold movedCuts; omega
  constructor
  · have split := split_counts p 3 (.inl rfl)
    by_cases hh : 5 ≤ h
    · have := no_exceptions q h hh
      omega
    · have := low (by omega)
      omega
  · intro hh
    have := low hh
    have split := split_counts p 4 (.inr ⟨rfl,hh⟩)
    omega

theorem profile (g : Rules M s f) (pr : q.Prime) (p : Trip M s q h l) :
    4*q ≤ l.length + 2*(capacity M) + max 20 (k-8) := by
  have hh := charge p
  have hz := zeros g pr p
  have ho := ones g pr p
  have ht := two_capacity g pr p
  have hl := left_bound q h
  have hs := single_bound p
  by_cases finalHead : 5 ≤ h
  · have out := outside p finalHead
    have exc := no_exceptions q h finalHead
    omega
  · have l0 : movedCuts q h = 0 := by unfold movedCuts; omega
    have exc := exceptions q h
    have all : (∑ i ∈ range q, countAt l i) ≤ l.length := totalWords q l
    omega

theorem many1009 {M : Machine (Fin 18)} {s f : Fin 18}
    {l : Log (Fin 18)} (g : Rules M s f) (p : Trip M s 1009 h l) :
    684 ≤ (often 1009 l 3).card ∧ (h ≤ 4 → 698 ≤ (often 1009 l 4).card) := by
  have pr : Nat.Prime 1009 := by norm_num
  obtain ⟨a,b⟩ := repeated g pr p
  have c := cap_bound g
  constructor
  · omega
  · intro hh
    have := b hh
    omega

#print axioms profile
#print axioms many1009
end Directional

-- ===== Ledger =====
/-! All crossing lengths. Two successive crossings carry a right state
    and a left state. Only the last left write is used to mark the zone.
    No assumption of sparse crossings, bounded area or fixed running time. -/
namespace Directional
open Sesame7Cuts Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {k q : ℕ} {M : Machine (Fin k)} {s f : Fin k}
variable {x y : Point (Fin k)} {l : Log (Fin k)} {b h : ℤ}

abbrev RecKey (k : ℕ) := List (Fin k) × Bool
def nextKey (d : ℕ) (odd : Bool) (z : (Fin k × (Bool × Fin k)) × RecKey k) : RecKey k :=
  (z.1.1 :: z.1.2.2 :: z.2.1, if odd = false ∧ d = 0 then z.1.2.1 else z.2.2)

def book (M : Machine (Fin k)) (odd : Bool) : ℕ → Finset (RecKey k)
  | 0 => if odd then (rightStates M).image (fun a => ([a],true)) else {([],true)}
  | d+1 => ((rightStates M ×ˢ signals M false) ×ˢ book M odd d).image (nextKey d odd)

def tag (z : Bool) (odd : Bool) (d : ℕ) : Bool :=
  if odd = false ∧ 0 < d then z else true

lemma book_size (M : Machine (Fin k)) (odd : Bool) (d : ℕ) :
    (book M odd d).card ≤ capacity M ^ d * (if odd then (rightStates M).card else 1) := by
  induction d with
  | zero =>
    cases odd
    · simp [book]
    · simp only [book,↓reduceIte,pow_zero,one_mul]
      exact card_image_le
  | succ d ih =>
    rw [book,pow_succ',mul_assoc]
    apply card_image_le.trans
    rw [card_product,card_product]
    exact Nat.mul_le_mul_left _ ih

lemma readPair {a c : Fin k} {tail : List (Fin k)}
    (p : Path M x l y) (hx : x.h < b)
    (w : word b l = a :: c :: tail) :
    a ∈ rightStates M ∧ ∃ (z : Bool) (m : Point (Fin k)) (r : Log (Fin k)),
      (z,c) ∈ signals M false ∧ m.h < b ∧ m.t b = z ∧ Path M m r y ∧ word b r = tail := by
  obtain ⟨u,m,l',su,e,ec,em,rest,wr⟩ := firstEdge p w
  have lu := su.mp hx
  have o := e.over ec
  have hm : m.h = b := by omega
  obtain ⟨v,d,hc,hs,_⟩ := e
  have hd : d = true := by split at hs <;> first | assumption | omega
  rw [hd,em] at hc
  refine ⟨mem_image_of_mem Prod.snd (memSignals hc),?_⟩
  obtain ⟨u',m',l'',su',e',ec',em',rest',wr'⟩ := firstEdge rest wr
  have hu' : ¬u'.h < b := fun h => (show ¬m.h < b by omega) (su'.mpr h)
  have o' := e'.over ec'
  have eq : u'.h = b := by omega
  have hm' : m'.h < b := by omega
  obtain ⟨v',d',hc',hs',write⟩ := e'
  have hd' : d' = false := by
    cases d' with
    | false => rfl
    | true => simp only [↓reduceIte] at hs'; omega
  rw [hd',em'] at hc'
  exact ⟨v',m',l'',memSignals hc',hm',by simp [write,eq],rest',wr'⟩

lemma encodeLog (p : Path M x l y) (hx : x.h < b) (odd : Bool) (d : ℕ)
    (len : (word b l).length = 2*d+odd.toNat) :
    (word b l, tag (y.t b) odd d) ∈ book M odd d := by
  induction d generalizing x l with
  | zero =>
    cases odd with
    | false =>
      have w := List.length_eq_zero_iff.mp (show (word b l).length = 0 by exact len)
      simp [tag,book,w]
    | true =>
      obtain ⟨a,w⟩ := List.length_eq_one_iff.mp (show (word b l).length = 1 by exact len)
      obtain ⟨u,m,l',su,e,ec,em,_,_⟩ := firstEdge p w
      have lu := su.mp hx
      have o := e.over ec
      obtain ⟨v,d,hc,hs,_⟩ := e
      have hd : d = true := by split at hs <;> first | assumption | omega
      rw [hd,em] at hc
      rw [w,book]
      exact mem_image.mpr ⟨a,mem_image_of_mem Prod.snd (memSignals hc),rfl⟩
  | succ d ih =>
    have two : ∃ a c tail, word b l = a :: c :: tail := by
      cases t : word b l with
      | nil => rw [t] at len; simp only [List.length_nil] at len;omega
      | cons a tail =>
        cases tail with
        | nil => rw [t] at len;simp only [List.length_cons,List.length_nil] at len;omega
        | cons c w => exact ⟨a,c,w,rfl⟩
    obtain ⟨a,c,tail,w⟩ := two
    obtain ⟨ha,z,m,r,hz,hm,hmz,rest,wr⟩ := readPair p hx w
    rw [w] at len
    simp only [List.length_cons] at len
    have keep := ih rest hm (by rw [wr];omega)
    rw [book]
    refine mem_image.mpr ⟨((a,z,c),word b r,tag (y.t b) odd d),
      mem_product.mpr ⟨mem_product.mpr ⟨ha,hz⟩,keep⟩,?_⟩
    by_cases zero : d = 0
    · subst d
      cases odd with
      | true => simp [nextKey,tag,w,wr]
      | false =>
        have empty : word b r = [] := List.length_eq_zero_iff.mp (by rw [wr];simp only [Bool.toNat_false] at len;omega)
        have last := (untouched rest hm empty (le_refl b)).trans hmz
        simp [nextKey,tag,w,wr,last]
    · simp [nextKey,tag,w,wr,zero,Nat.pos_of_ne_zero zero]

theorem group_size (g : Rules M s f) (pr : q.Prime) (p : Trip M s q h l)
    (odd : Bool) (d : ℕ) :
    (group q h l (2*d + odd.toNat)).card ≤
      capacity M ^ d * (if odd then (rightStates M).card else 1) := by
  apply le_trans _ (book_size M odd d)
  apply card_le_card_of_injOn fun i => (word (cut i) l,tag ((finish s q h).t (cut i)) odd d)
  · intro i hi
    exact encodeLog p (by simp [src,absAt,cut];omega) odd d (group_member hi).2.2
  intro i hi j hj e
  obtain ⟨eq,et⟩ := Prod.mk.inj e
  obtain ⟨ai,ci,ei⟩ := group_member hi
  obtain ⟨aj,cj,ej⟩ := group_member hj
  apply sameZone g pr p ai aj _ eq
  have pi := parAt p i
  have pj := parAt p j
  cases odd with
  | true =>
    simp only [Bool.toNat_true] at ei ej
    have li : cut i ≤ h := by omega
    have lj : cut j ≤ h := by omega
    simp [zone,li,lj]
  | false =>
    simp only [Bool.toNat_false] at ei ej
    rw [zone_bit s ci (by omega),zone_bit s cj (by omega)]
    by_cases hd : 0 < d
    · simp [tag,hd] at et
      rw [et]
    · rw [empty_bit p ai (by omega),empty_bit p aj (by omega)]

#print axioms group_size
end Directional

-- ===== Trade =====
/-! Inverting the time estimate using an arbitrary number of crossing levels. -/
namespace Directional
open Sesame7Cuts Finset
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {k q : ℕ} {M : Machine (Fin k)} {s f : Fin k}
variable {l : Log (Fin k)} {h : ℤ}

/-- If the final head is on the right of a cut, it is crossed oddly often.
Two extra moves per such cut must be spent outside the whole counted block. -/
def credit (D n : ℕ) := D - (n + 2*(n%2))
def fee (P R D : ℕ) :=
  ∑ n ∈ range D, credit D n * (P^(n/2) * (if n%2 = 0 then 1 else R))
def slack (P R D : ℕ) := max (4*D + fee P 0 D) (fee P R D - 12)

lemma all_charge (p : Trip M s q h l) (D : ℕ) :
    D*q ≤ (∑ i ∈ range q, countAt l i) + 2*(leftCuts q h).card +
      D * (exceptCuts q h).card + ∑ n ∈ range D, credit D n * (group q h l n).card := by
  have atom (i : ℕ) : D ≤ countAt l i + 2*(if cut i ≤ h then 1 else 0) +
      D * (if ¬ clean q h i then 1 else 0) +
      ∑ n ∈ range D, credit D n * (if clean q h i ∧ countAt l i = n then 1 else 0) := by
    by_cases good : clean q h i
    · by_cases low : countAt l i < D
      · have hit := single_le_sum
          (f := fun n => credit D n * (if clean q h i ∧ countAt l i = n then (1:ℕ) else 0))
          (fun _ _ => Nat.zero_le _) (mem_range.mpr low)
        simp only [good,true_and,↓reduceIte,mul_one] at hit
        have even := parAt p i
        simp only [good,true_and,not_true_eq_false,↓reduceIte,mul_zero,add_zero]
        unfold credit at *
        split <;> omega
      · omega
    · simp only [good,not_false_eq_true,↓reduceIte,mul_one]
      omega
  have tot := sum_le_sum (s:=range q) (fun i _ => atom i)
  simp only [sum_add_distrib,sum_const,card_range,smul_eq_mul] at tot
  rw [sum_comm (s:=range q) (t:=range D)] at tot
  simp only [← mul_sum,sum_boole,Nat.cast_id] at tot
  rw [mul_comm D q]
  exact tot

lemma countFee (g : Rules M s f) (pr : q.Prime) (p : Trip M s q h l)
    {P R : ℕ} (cp : capacity M ≤ P) (cr : 5 ≤ h → (rightStates M).card ≤ R)
    (D : ℕ) : (∑ n ∈ range D, credit D n * (group q h l n).card) ≤ fee P R D := by
  apply sum_le_sum
  intro n _
  apply Nat.mul_le_mul_left
  have hp : capacity M ^ (n/2) ≤ P ^ (n/2) := Nat.pow_le_pow_left cp _
  by_cases ev : n%2 = 0
  · have c := group_size g pr p false (n/2)
    simpa only [Bool.toNat_false,Bool.false_eq_true,add_zero,show 2*(n/2) = n by omega,ev,↓reduceIte,mul_one]
      using c.trans (Nat.mul_le_mul_right _ hp)
  · by_cases big : 5 ≤ h
    · have c := group_size g pr p true (n/2)
      simp only [Bool.toNat_true,show 2*(n/2)+1 = n by omega,↓reduceIte] at c
      rw [ite_eq_right ev]
      exact c.trans (Nat.mul_le_mul hp (cr big))
    · have zero : (group q h l n).card = 0 := by
        apply card_eq_zero.mpr
        apply eq_empty_iff_forall_notMem.mpr
        intro i hi
        have hx := (group_member hi).2.2
        have par := parAt p i
        unfold cut at par
        omega
      rw [zero]
      exact Nat.zero_le _

theorem tradeTrip (g : Rules M s f) (pr : q.Prime) (p : Trip M s q h l)
    {P R : ℕ} (cp : capacity M ≤ P) (cr : (rightStates M).card ≤ R)
    (D : ℕ) : D*q ≤ l.length + slack P R D := by
  have h0 := all_charge p D
  have lc := left_bound q h
  unfold slack
  by_cases big : 5 ≤ h
  · have out := outside p big
    have c := countFee g pr p cp (fun _ => cr) D
    rw [no_exceptions q h big,mul_zero] at h0
    omega
  · have c := countFee g pr p cp (R:=0) (fun hh => (big hh).elim) D
    have z : movedCuts q h = 0 := by unfold movedCuts;omega
    have all : (∑ i ∈ range q, countAt l i) ≤ l.length := totalWords q l
    have exc := Nat.mul_le_mul_left D (exceptions q h)
    rw [mul_comm D 4] at exc
    omega

theorem tradeRun (g : Rules M s f) (pr : q.Prime) {t : ℕ}
    (r : run M (pair s 2 q) t = some (pair s (q+2) 2))
    {P R : ℕ} (cp : capacity M ≤ P) (cr : (rightStates M).card ≤ R)
    (D : ℕ) : D*q ≤ t + slack P R D := by
  obtain ⟨l,y,path,len,relY⟩ := extract (x:=src s q) (by simpa only [src,rel_abs] using r)
  have p : Trip M s q y.h l := by
    change Path M (src s q) l (absAt (pair s (q+2) 2) y.h)
    rw [← relY,abs_rel]
    exact path
  rw [← len]
  exact tradeTrip g pr p cp cr D

theorem needNineteen (g : Rules M s f) (pr : q.Prime) {t : ℕ}
    (r : run M (pair s 2 q) t = some (pair s (q+2) 2))
    (D : ℕ) (fast : t + slack 306 18 D < D*q) : 19 ≤ k := by
  by_contra hk
  have u : k ≤ 18 := by omega
  have cp : capacity M ≤ 306 := (cap_bound g).trans
    (Nat.mul_le_mul u (show k-1 ≤ 17 by omega))
  have cr : (rightStates M).card ≤ 18 :=
    (card_le_univ _).trans (by simpa using u)
  exact (not_le_of_gt fast) (tradeRun g pr r cp cr D)

theorem million {t : ℕ} (g : Rules M s f)
    (r : run M (pair s 2 1000003) t = some (pair s 1000005 2))
    (fast : t < 5805966) : 19 ≤ k := by
  apply needNineteen (q:=1000003) g (by norm_num) r 6
  have hs : slack 306 18 6 = 194052 := by decide +kernel
  omega

set_option maxRecDepth 100000 in
lemma primeBillion : Nat.Prime 1000000007 := by norm_num

theorem billion {t : ℕ} (g : Rules M s f)
    (r : run M (pair s 2 1000000007) t = some (pair s 1000000009 2))
    (fast : t < 7940616386) : 19 ≤ k := by
  apply needNineteen (q:=1000000007) g primeBillion r 8
  have hs : slack 306 18 8 = 59383670 := by decide +kernel
  omega

#print axioms million
#print axioms billion
#print axioms tradeRun
#print axioms needNineteen
end Directional

-- ===== Reach =====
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

lemma grow (hp : 2 ≤ p) (hq : 2 ≤ q) (a : Decr M s p q h l)
    (fast : l.length < 2*(p+q)+5) (r : ℕ) (hr : q ≤ r) :
    R M (pair s p r) (pair s (p-1) (r+1)) := by
  have eh := fast_center hp a fast
  subst h
  let b : ℤ := p + (q : ℤ) + 3
  have none := (untouched a b (by simp only [input,absAt,decEnd,b];omega)).2
  have z : Path M (input s p r) [] (input s p r) := .nil _
  have sy : synced b (input s p q) (input s p r) := by simp [synced,input,absAt]
  obtain ⟨_,L,path,_⟩ := splice (a := 0) (by unfold b;omega) a z sy none
  have one : join b (input s p q) (input s p r) = input s p r := by
    have h0 : (0:ℤ) < b := by unfold b;omega
    simp only [join,input,absAt,h0,↓reduceIte]
    congr 1
    funext i
    unfold joinT
    split
    · simp only [pair,decide_eq_decide]
      unfold b at *
      omega
    · rfl
  have two : join b (decEnd s p q 0) (input s p r) =
      absAt (pair s (p-1) (r+1)) 0 := by
    have h0 : (0:ℤ) < b := by unfold b;omega
    simp only [join,input,decEnd,absAt,h0,↓reduceIte]
    congr 1
    funext i
    unfold joinT
    split <;> simp only [pair,decide_eq_decide] <;> unfold b at * <;> omega
  rw [one,two] at path
  exact ⟨L.length,by simpa only [input,rel_abs] using path.relative⟩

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

-- ===== LargePrime =====
/-! The head must travel out to the right on *every* decrement
with prime left input. The argument uses elementary long composite
intervals. No uniformity assumption on the transition table is made. -/
namespace Excursion
open Sesame7Cuts
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {σ : Type} {M : Machine σ} {s f : σ} {p q : ℕ}

theorem gap (p q : ℕ) :
    ∃ r ≥ q, r.Prime ∧ ∀ u, r < u → u ≤ r+p → ¬ u.Prime := by
  obtain ⟨a,ha,pa⟩ := Nat.exists_infinite_primes (p+q+2)
  let b := a.factorial+1
  have ab : a ≤ b := (Nat.self_le_factorial a).trans (by unfold b;omega)
  let r := Nat.findGreatest Nat.Prime b
  have ar : a ≤ r := Nat.le_findGreatest ab pa
  have rb : r ≤ b := Nat.findGreatest_le _
  refine ⟨r,by omega,Nat.findGreatest_spec ab pa,?_⟩
  intro u hu up
  by_cases small : u ≤ b
  · exact Nat.findGreatest_is_greatest hu small
  let d := u-a.factorial
  have pos : 2 ≤ d := by unfold d b at *; omega
  have le : d ≤ a := by unfold d b at *;omega
  have e : u = a.factorial + d := by unfold d b at *;omega
  have div : d ∣ u := by
    rw [e]
    exact dvd_add (Nat.dvd_factorial (by omega) le) dvd_rfl
  exact Nat.not_prime_of_dvd_of_lt div pos (by have := Nat.factorial_pos a; omega)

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

lemma conflict (g : Rules M s f) (hp : p.Prime) (hr : q.Prime)
    (clear : ∀ u, q < u → u ≤ q+p → ¬ u.Prime)
    (small : R M (pair s p q) (pair s (p-1) (q+1))) : False := by
  have ep := hp.two_le
  have er := hr.two_le
  have endrun := end_of_no_pair (p:=p-1) (q:=q+1) g (by omega) (by omega)
    (fun a b ha h v => clear b (by omega) (by omega) v.2)
  obtain ⟨j,y⟩ := small.trans endrun
  obtain ⟨i,_,x⟩ := (g.update p q ep er).1 ⟨hp,hr⟩
  obtain ⟨u,_,h⟩ := R.after (g.halt _) y x
  have := mono_output (p:=p+q) (q:=2) g (by omega) le_rfl ⟨u,h⟩
  omega

theorem prime_left (g : Rules M s f) (hp : p.Prime) (hq : 2 ≤ q)
    {t : ℕ} (r : run M (pair s p q) t = some (pair s (p-1) (q+1))) :
    2*(p+q)+5 ≤ t := by
  by_contra bad
  obtain ⟨l,z,a,n,hz⟩ := extract (x:=input s p q) (by simpa only [input,rel_abs] using r)
  have b : Decr M s p q z.h l := by
    unfold Decr decEnd
    rw [← hz,abs_rel]
    exact a
  obtain ⟨v,hv,pr,clear⟩ := gap p q
  exact conflict g hp pr clear (grow hp.two_le hq b (by omega) v hv)

#print axioms prime_left
end Excursion

-- ===== Chains =====
/-! A whole forced computation on an odd total. Intermediate pairs can be
visited out of order only at the cost of a repeat; the final halt ensures
uniqueness of the total running time. -/
namespace Excursion
open Sesame7Cuts Finset
set_option autoImplicit false
set_option maxHeartbeats 4000000
variable {σ : Type} {M : Machine σ} {s f : σ} {n p q : ℕ}

def weight (N low b : ℕ) :=
  ∑ i ∈ range (b+1), if low < i ∧ i.Prime then 2*(N-i)+3 else 0

lemma singleCost (g : Rules M s f) (hp : 2 ≤ p) (hq : 2 ≤ q)
    {t : ℕ} (r : run M (pair s p q) t = some (pair s (p-1) (q+1))) :
    2*(p+1) + (if p.Prime then 2*q+3 else 0) ≤ t := by
  split
  · rename_i pr
    have := prime_left g pr hq r
    omega
  · simpa using downcost hp hq r

lemma descent (g : Rules M s f) (N a b : ℕ) (low : 1 ≤ a) (le : a ≤ b)
    (hi : b+2 ≤ N) (bad : ∀ j, a < j → j ≤ b → ¬ (j.Prime ∧ (N-j).Prime)) :
    ∃ t, run M (pair s b (N-b)) t = some (pair s a (N-a)) ∧
      (b+1)*(b+2) + weight N a b ≤ t + (a+1)*(a+2) := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases endp : a = b+1
    · subst a
      have zero : weight N (b+1) (b+1) = 0 := by
        apply sum_eq_zero
        intro i h
        have hz := mem_range.mp h
        simp [show ¬ b+1 < i by omega]
      exact ⟨0,rfl,by rw [zero];omega⟩
    obtain ⟨t,r,e⟩ := ih (by omega) (by omega) (fun j x y => bad j x (by omega))
    obtain ⟨u,_,d⟩ := (g.update (b+1) (N-(b+1)) (by omega) (by omega)).2
      (bad (b+1) (by omega) le_rfl)
    have c := singleCost g (by omega : 2 ≤ b+1) (by omega : 2 ≤ N-(b+1)) d
    rw [Nat.add_sub_cancel,show N-(b+1)+1=N-b by omega] at d
    refine ⟨u+t,by rw [run_add,d];exact r,?_⟩
    have add : weight N a (b+1) = weight N a b +
        (if (b+1).Prime then 2*(N-(b+1))+3 else 0) := by
      unfold weight
      rw [sum_range_succ]
      simp only [show a < b+1 by omega,true_and]
    rw [add,show (b+1+1)*(b+1+2)=(b+1)*(b+2)+2*(b+1+1) by ring]
    omega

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

lemma three_away (hn : 5 ≤ n) (pr : n.Prime) (twin : (n+2).Prime) :
    ¬ (n+4).Prime := by
  have avoid (i : ℕ) (h : 5 ≤ i) (q : i.Prime) : ¬ i%3=0 := by
    intro e
    exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero e) (by decide : 2 ≤ 3)
      (by omega : 3 < i) q
  intro h
  have a := avoid _ hn pr
  have b := avoid (n+2) (by omega) twin
  have c := avoid (n+4) (by omega) h
  omega

def lastIndex (n : ℕ) := if (n+2).Prime then n+4 else n+2

lemma skip (g : Rules M s f) (hn : 5 ≤ n) (pr : n.Prime) :
    n+2 ≤ lastIndex n ∧ lastIndex n%2=1 ∧ ¬ (lastIndex n).Prime ∧
    R M (pair s (n+2) 2) (pair s (lastIndex n) 2) := by
  have x := pr.eq_two_or_odd
  unfold lastIndex
  split
  · rename_i twin
    exact ⟨by omega,by omega,three_away hn pr twin,((g.update (n+2) 2 (by omega)
      le_rfl).1 ⟨twin,Nat.prime_two⟩).r⟩
  · rename_i nt
    exact ⟨le_refl _,by omega,nt,0,rfl⟩

end Excursion

-- ===== Double =====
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

def stride (p q d m : ℕ) := d * (2 * (p+q).factorial * m)

lemma stride_pos (p q : ℕ) (dd : 0 < d) {m : ℕ} (hm : 0 < m) :
    0 < stride p q d m := by
  unfold stride
  exact Nat.mul_pos dd (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.factorial_pos _)) hm)

lemma stride_div {u m : ℕ} (dd : 0 < d) (hm : 0 < m)
    (hu : 2 ≤ u) (hi : u ≤ p+q) :
    ¬ (u+stride p q d m).Prime := by
  have sub : u ∣ stride p q d m :=
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (Nat.dvd_factorial (by omega : 0 < u) hi) 2) m) d
  exact Nat.not_prime_of_dvd_of_lt (dvd_add dvd_rfl sub) hu
    (Nat.lt_add_of_pos_right (stride_pos p q dd hm))

lemma stretched (g : Rules M s f) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (dd : 0 < d) (odd : side = true → (p+q)%2=1) {m : ℕ} (hm : 0 < m) :
    R M (rel (initial s p q side (stride p q d m))) (out f (p+q+stride p q d m)) := by
  let z := stride p q d m
  have sum : p+q+z = (p+z)+q := by omega
  cases side with
  | false =>
    simp only [initial,Bool.false_eq_true,↓reduceIte,input,rel_abs]
    rw [Nat.add_assoc]
    apply end_of_no_pair g (by omega) (by omega)
    intro u v hu eq proof
    have comp := stride_div (p:=p) (q:=q) (u:=p+q-u) dd hm (by omega) (by omega)
    rw [show p+q-u + stride p q d m=v by omega] at comp
    exact comp proof.2
  | true =>
    have sub : 2 ∣ z := dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_left (dvd_mul_right 2 _) m) d
    have oz := Nat.mod_eq_zero_of_dvd sub
    have old := odd rfl
    have now : ((p+z)+q)%2=1 := by omega
    simp only [initial,↓reduceIte,input,rel_abs]
    rw [sum]
    apply end_of_no_pair g (by omega) hq
    intro u v _ eq pr
    have comp := stride_div (p:=p) (q:=q) (u:=p+q-2) dd hm (by omega) (by omega)
    rcases odd_helper now eq pr.1 pr.2 with e | e
    · exact comp ((show v=p+q-2 + stride p q d m by unfold z at *; omega) ▸ pr.2)
    · exact comp ((show u=p+q-2 + stride p q d m by unfold z at *; omega) ▸ pr.1)

lemma pump (bound : band p q side a d) (dd : 0 < d)
    (path : Path M (input s p q) l (absAt (goal s true (p+q-2)) h))
    (e : zone true (p+q-2) h a = zone true (p+q-2) h (a+d))
    (w : word a l = word (a+d) l) :
    ∀ i : ℕ, ∃ L, Path M (initial s p q side (d*i)) L
      (last s true (p+q-2) h (zone true (p+q-2) h a) (d*i)) ∧
      word a L = word a l := by
  intro i
  induction i with
  | zero =>
    refine ⟨l,?_,rfl⟩
    simpa [initial,last,inc,moved] using path
  | succ i ih =>
    obtain ⟨L,H,W⟩ := ih
    have same : synced (a+d) (input s p q) (tr d (initial s p q side (d*i))) := by
      cases side <;> simp only [band,Bool.false_eq_true,↓reduceIte] at bound <;>
        simp only [synced,tr,initial,input,absAt,Bool.false_eq_true,↓reduceIte] <;> omega
    have eq : word (a+d) l = word (a+d) (shift d L) := by rw [shift_word,W,w]
    obtain ⟨_,t,F,T⟩ := splice (a:=a) (by omega) path (H.translate d) same eq
    rw [initial_join bound,last_join dd e] at F
    rw [Nat.mul_succ, Nat.add_comm (d*i)]
    exact ⟨t,F,T⟩

theorem separate (g : Rules M s f) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (odd : side = true → (p+q)%2=1)
    (path : Path M (input s p q) l (absAt (pair s (p+q) 2) h))
    (bound : band p q side a d) (dd : 0 < d)
    (e : zone true (p+q-2) h a = zone true (p+q-2) h (a+d)) :
    word a l ≠ word (a+d) l := by
  intro w
  have v : Path M (input s p q) l (absAt (goal s true (p+q-2)) h) := by
    simpa only [goal,↓reduceIte,show p+q-2+2=p+q by omega] using path
  let j := zone true (p+q-2) h a
  have tail (m : ℕ) (hm : 0 < m) :
      R M (goal s true (inc j (p+q-2) (stride p q d m))) (out f (p+q+stride p q d m)) := by
    obtain ⟨L,b,_⟩ := pump bound dd v e w (2*(p+q).factorial*m)
    obtain ⟨t,z⟩ := stretched g hp hq dd odd hm
    have exp : run M (rel (initial s p q side (stride p q d m))) L.length =
        some (goal s true (inc j (p+q-2) (stride p q d m))) := by
      simpa only [last,rel_abs,j,stride] using b.relative
    obtain ⟨u,_,r⟩ := R.after (g.halt _) z exp
    exact ⟨u,r⟩
  by_cases hit : j=1
  · have c := tail 1 (by decide)
    simp only [inc,hit,↓reduceIte,goal] at c
    have := mono_output g (by omega) le_rfl c
    omega
  · have a1 := tail 1 (by decide)
    have a2 := tail 2 (by decide)
    simp only [inc,hit,↓reduceIte] at a1 a2
    have eq := out_inj (a1.unique a2 (g.halt _) (g.halt _))
    have pos := stride_pos p q dd (by decide : 0<1)
    rw [show stride p q d 2 = 2*stride p q d 1 by unfold stride;ring] at eq
    omega

#print axioms separate
end DoubleCuts

-- ===== SpliceCost =====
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

variable {p q d : ℕ} {s : σ} {h : ℤ} {l : Log σ} {side : Bool}
lemma pumpCost (bound : band p q side a d) (dd : 0 < d)
    (path : Path M (input s p q) l (absAt (goal s true (p+q-2)) h))
    (e : zone true (p+q-2) h a = zone true (p+q-2) h (a+d))
    (w : word a l = word (a+d) l) :
    ∀ i : ℕ, ∃ L, Path M (initial s p q side (d*i)) L
      (last s true (p+q-2) h (zone true (p+q-2) h a) (d*i)) ∧
      word a L = word a l ∧ L.length ≤ l.length*(i+1) := by
  intro i
  induction i with
  | zero =>
    refine ⟨l,?_,rfl,by simp⟩
    simpa [initial,last,inc,moved] using path
  | succ i ih =>
    obtain ⟨L,H,W,small⟩ := ih
    have same : synced (a+d) (input s p q) (tr d (initial s p q side (d*i))) := by
      cases side <;> simp only [band,Bool.false_eq_true,↓reduceIte] at bound <;>
        simp only [synced,tr,initial,input,absAt,Bool.false_eq_true,↓reduceIte] <;> omega
    have eq : word (a+d) l = word (a+d) (shift d L) := by rw [shift_word,W,w]
    obtain ⟨_,t,F,T,lt⟩ := spliceCost (a:=a) (by omega) path (H.translate d) same eq
    rw [initial_join bound,last_join dd e] at F
    rw [Nat.mul_succ, Nat.add_comm (d*i)]
    refine ⟨t,F,T,?_⟩
    simp only [shift,List.length_map] at lt
    rw [Nat.mul_succ l.length (i+1)]
    omega

#print axioms pumpCost
end DoubleCuts

-- ===== Order =====
/-! Ordering of all mandatory pair updates. An absolute or translated
configuration cannot repeat on any trajectory reachable from a pair.
No unproved instance of the Goldbach conjecture is needed. -/
namespace PairOrder
open Sesame7Cuts Excursion
set_option autoImplicit false
set_option maxHeartbeats 2500000
variable {σ : Type} {M : Machine σ} {s f : σ} {p q n : ℕ} {c u v : Config σ}

lemma transfer (cycle : Hit M c c) (later : R M c u) : Hit M u u := by
  obtain ⟨t,h,g⟩ := cycle
  obtain ⟨i,w⟩ := later
  have e : run M c (i+t) = run M c (t+i) := by rw [Nat.add_comm]
  rw [run_add,run_add M c t,w,g,Option.bind_some,Option.bind_some,w] at e
  exact ⟨t,h,e⟩

lemma noTerminal (cycle : Hit M c c) (later : R M c u) (last : step M u = none) : False := by
  obtain ⟨t,h,r⟩ := transfer cycle later
  obtain ⟨v,k,_⟩ := R.after last (show run M u 0 = some u by rfl) r
  omega

lemma earlier {t : ℕ} (pos : 0 < t) (cycle : run M c t = some c)
    (later : R M c u) : ∃ i < t, run M c i = some u := by
  obtain ⟨n,r⟩ := later
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases lt : n < t
    · exact ⟨n,lt,r⟩
    have h : run M c (t+(n-t)) = some u := by rw [show t+(n-t)=n by omega]; exact r
    rw [run_add,cycle,Option.bind_some] at h
    exact ih _ (by omega) h

lemma nextOrStop (g : Rules M s f) (hp : 1 ≤ p) (hq : 2 ≤ q) :
    R M (pair s p q) (out f (p+q)) ∨ R M (pair s p q) (pair s (p+q) 2) := by
  induction p using Nat.strong_induction_on generalizing q with
  | ind p ih =>
    by_cases e : p = 1
    · subst p
      rw [Nat.add_comm]
      exact .inl (g.unit _ hq).r
    have z := g.update p q (by omega) hq
    by_cases bx : p.Prime ∧ q.Prime
    · exact .inr (z.1 bx).r
    have ww := (z.2 bx).r
    have go := ih (p-1) (by omega) (q:=q+1) (by omega) (by omega)
    rw [show p-1+(q+1)=p+q by omega] at go
    exact go.imp (R.trans ww) (R.trans ww)

lemma march (g : Rules M s f) (hn : 1 ≤ n) (i : ℕ) :
    (∃ m ≤ n+2*i, R M (pair s n 2) (out f m)) ∨
    R M (pair s n 2) (pair s (n+2*i) 2) := by
  induction i with
  | zero => exact .inr ⟨0,by simp [run]⟩
  | succ i ih =>
    rcases ih with ⟨m,l,h⟩|a
    · exact .inl ⟨m,by omega,h⟩
    rcases nextOrStop g (show 1 ≤ n+2*i by omega) le_rfl with b|b
    · exact .inl ⟨_,by omega,a.trans b⟩
    rw [show n+2*(i+1)=n+2*i+2 by omega]
    exact .inr (a.trans b)

lemma topNoLoop (g : Rules M s f) (hn : 1 ≤ n) :
    ¬ Hit M (pair s n 2) (pair s n 2) := by
  intro loop
  obtain ⟨t,pos,r⟩ := loop
  rcases march g hn t with ⟨m,_,stop⟩ | reached
  · exact noTerminal ⟨t,pos,r⟩ stop (g.halt _)
  obtain ⟨i,lo,z⟩ := earlier pos r reached
  obtain ⟨l,y,path,len,view⟩ := extract (x:=input s n 2) (by simpa only [input,rel_abs] using z)
  let high : ℤ := y.h + (n:ℤ) + 2*t + 4
  have back := span path
  simp only [input,absAt] at back
  have eq : (input s n 2).t high = y.t high :=
    (untouched path high (by simp only [input,absAt,high];omega)).1
  have yH : absAt (pair s (n+2*t) 2) y.h = y := by rw [← view,abs_rel]
  have fx : (input s n 2).t high = false := by
    simp only [input,absAt,pair,high,decide_eq_false_iff_not]
    omega
  have fy : y.t high = true := by
    rw [← yH]
    simp only [absAt,pair,high,decide_eq_true_eq]
    omega
  simp [fx,fy] at eq

theorem noLoop (g : Rules M s f) (hp : 1 ≤ p) (hq : 2 ≤ q) :
    ¬ Hit M (pair s p q) (pair s p q) := by
  intro loop
  rcases nextOrStop g hp hq with stop|a
  · exact noTerminal loop stop (g.halt _)
  · exact topNoLoop g (by omega) (transfer loop a)

lemma distinctTime (g : Rules M s f) (hp : 1 ≤ p) (hq : 2 ≤ q)
    {t i : ℕ} (a : run M c t = some (pair s p q)) (b : run M c i = some (pair s p q)) :
    t = i := by
  have cmp (m n : ℕ) (lt : m < n)
      (a : run M c m = some (pair s p q)) (b : run M c n = some (pair s p q)) : False := by
    have h : run M c (m+(n-m)) = some (pair s p q) := by
      rw [show m+(n-m)=n by omega]; exact b
    rw [run_add,a,Option.bind_some] at h
    exact noLoop g hp hq ⟨n-m,by omega,h⟩
  rcases lt_trichotomy t i with lt|e|gt
  · exact (cmp t i lt a b).elim
  · exact e
  · exact (cmp i t gt b a).elim

#print axioms noLoop
#print axioms distinctTime
end PairOrder

-- ===== Terminal =====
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

-- ===== Unpump =====
/-! A left block cannot be pumped even on an even total.
A fixed output would give a cycle. A growing output would give
linearly many copies, too fast for an arbitrarily long forced descent.
Only the positive-step relative specification is used. -/
namespace DoubleCuts
open Sesame7Cuts Excursion PairOrder
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {σ : Type} {M : Machine σ} {s f : σ} {p q d : ℕ}
         {h a : ℤ} {l : Log σ} {side : Bool}

lemma nonfixed (g : Rules M s f) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (dd : 0 < d) :
    ¬ R M (pair s (p+stride p q d 2) q) (pair s (p+q) 2) := by
  let z := stride p q d 2
  have big : 4 ≤ z := by
    have : 0 < d*(p+q).factorial := Nat.mul_pos dd (Nat.factorial_pos _)
    rw [show z=4*(d*(p+q).factorial) by unfold z stride;ring]
    omega
  let j := 2*(d*(p+q).factorial)-1
  have eq : (p+q)+2*j+2=p+z+q := by
    rw [show z=4*(d*(p+q).factorial) by unfold z stride;ring]
    unfold j
    have : 0 < d*(p+q).factorial := Nat.mul_pos dd (Nat.factorial_pos _)
    omega
  rintro ⟨t,back⟩
  have pos : 0 < t := by
    by_contra! h0
    obtain rfl : t = 0 := by omega
    have same := Option.some.inj back
    have H := congrArg (fun x : Config σ => x.2 ((p:ℤ)+z+q+2)) same
    simp only [pair,decide_eq_decide] at H
    unfold z at *
    omega
  rcases march g (show 1 ≤ p+q by omega) j with ⟨m,lo,w⟩|⟨u,r⟩
  · have b := mono_output g (by omega : 1 ≤ p+z) hq ((show R M (pair s (p+z) q) (pair s (p+q) 2) from ⟨t,back⟩).trans w)
    omega
  have bad : ∀ v, p+z < v → v ≤ p+q+2*j → ¬ (v.Prime ∧ (p+z+q-v).Prime) := by
    intro v hl hh h
    have c := stride_div (p:=p) (q:=q) (u:=v-z) dd (by decide : 0<2) (by omega) (by omega)
    rw [show v-z+stride p q d 2=v by change v-z+z=v;omega] at c
    exact c h.1
  obtain ⟨y,down,_⟩ := descent g (p+z+q) (p+z) (p+q+2*j)
    (by omega) (by omega) (by omega) bad
  rw [show p+z+q-(p+q+2*j)=2 by omega,show p+z+q-(p+z)=q by omega] at down
  apply noLoop g (show 1 ≤ p+z by omega) hq
  exact ⟨t+(u+y),by omega,by rw [run_add,back,Option.bind_some,run_add,r];exact down⟩

lemma expensive (g : Rules M s f) {P B t i : ℕ}
    (hp : i+2 ≤ P) (hB : 2*B ≤ i) (hq : 2 ≤ q)
    (bad : ∀ j, P-B < j → j ≤ P → ¬ j.Prime)
    (run1 : run M (pair s P q) t = some (pair s (P+q) 2)) :
    B*(i+1) ≤ t := by
  let A := P-B
  obtain ⟨u,r,lb⟩ := descent g (P+q) A P (by unfold A;omega)
    (by unfold A;omega) (by omega) (fun j x y pr => bad j x y pr.1)
  rw [show P+q-P=q by omega] at r
  rcases nextOrStop g (show 1 ≤ A by unfold A;omega)
      (show 2 ≤ P+q-A by unfold A;omega) with stop | later
  · rw [show A+(P+q-A)=P+q by unfold A;omega] at stop
    obtain ⟨x,atEnd⟩ := (show R M (pair s P q) (pair s A (P+q-A)) from ⟨u,r⟩).trans stop
    obtain ⟨v,_,s1⟩ := R.after (g.halt _) atEnd run1
    have := mono_output g (show 1 ≤ P+q by omega) le_rfl ⟨v,s1⟩
    omega
  rw [show A+(P+q-A)=P+q by unfold A;omega] at later
  obtain ⟨v,rv⟩ := later
  have ht := distinctTime g (by omega : 1 ≤ P+q) le_rfl run1
    (show run M (pair s P q) (u+v) = _ by rw [run_add,r];exact rv)
  have eq : (P+1)*(P+2) = (A+1)*(A+2) + B*(P+A+3) := by
    rw [show P=A+B by unfold A;omega];ring
  have le := Nat.mul_le_mul_left B (show i+1 ≤ P+A+3 by omega)
  omega

lemma nonlinear (g : Rules M s f) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (dd : 0 < d) (L : ℕ) :
    ¬ (∀ i : ℕ, ∃ t ≤ L*(i+1),
      run M (pair s (p+d*i) q) t = some (pair s (p+d*i+q) 2)) := by
  intro faster
  let B := L+1
  let b := p+d*(2*B)
  let i := 2*B+b.factorial
  let P := p+d*i
  let z := d*b.factorial
  have large : 2*B+2 ≤ b := by
    have := Nat.mul_le_mul_right (2*B) dd
    unfold b
    omega
  have pos : 0 < z := Nat.mul_pos dd (Nat.factorial_pos _)
  have simple : P=b+z := by unfold P b i z;ring
  have hp1 : i+2 ≤ P := by have := Nat.mul_le_mul_right i dd;unfold P;omega
  have bad : ∀ j, P-B < j → j ≤ P → ¬ j.Prime := by
    intro j hl hh
    have h : j-z ∣ z := dvd_mul_of_dvd_right
      (Nat.dvd_factorial (by omega : 0 < j-z) (by omega : j-z ≤ b)) d
    have e := dvd_add (dvd_refl (j-z)) h
    rw [show j-z+z=j by omega] at e
    exact Nat.not_prime_of_dvd_of_lt e (by omega) (by omega)
  obtain ⟨t,hi,r⟩ := faster i
  have c := expensive g hp1 (show 2*B ≤ i by unfold i;omega) hq bad r
  have : L*(i+1) < B*(i+1) := Nat.mul_lt_mul_of_pos_right (by unfold B;omega) (by omega)
  omega

theorem both (g : Rules M s f) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (path : Path M (input s p q) l (absAt (pair s (p+q) 2) h))
    (bound : band p q side a d) (dd : 0 < d)
    (e : zone true (p+q-2) h a = zone true (p+q-2) h (a+d)) :
    word a l ≠ word (a+d) l := by
  cases side with
  | false => exact separate g hp hq (by simp) path bound dd e
  | true =>
    intro w
    have v : Path M (input s p q) l (absAt (goal s true (p+q-2)) h) := by
      simpa only [goal,↓reduceIte,show p+q-2+2=p+q by omega] using path
    have family := pumpCost bound dd v e w
    by_cases eq : zone true (p+q-2) h a = 1
    · apply nonlinear g hp hq dd l.length
      intro i
      obtain ⟨L,u,_,small⟩ := family i
      exact ⟨L.length,small,by
        simpa only [last,initial,rel_abs,input,goal,inc,eq,↓reduceIte,
          show p+q-2+d*i+2=p+d*i+q by omega] using u.relative⟩
    · apply nonfixed g hp hq dd
      obtain ⟨L,u,_,_⟩ := family (2*(p+q).factorial*2)
      exact ⟨L.length,by
        simpa only [last,initial,rel_abs,input,goal,inc,eq,↓reduceIte,
          show p+q-2+2=p+q by omega,stride] using u.relative⟩

#print axioms both
end DoubleCuts

-- ===== Unseen =====
namespace DoubleCuts
open Sesame7Cuts Excursion
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {k p q : ℕ} {M : Machine (Fin k)} {s f : Fin k} {h a : ℤ} {l : Log (Fin k)}

abbrev Raise (M : Machine (Fin k)) (s : Fin k) (p q : ℕ) (h : ℤ) (l : Log (Fin k)) :=
  Path M (input s p q) l (absAt (pair s (p+q) 2) h)

lemma visible (g : Rules M s f) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (path : Raise M s p q h l) (lo : 0 < a) (hi : a ≤ (p:ℤ)+q+2) :
    word a l ≠ [] := by
  intro w
  let N : ℤ := p+(q:ℤ)
  have same := fun i (ge : a ≤ i) => Directional.untouched path
    (by simpa only [input,absAt] using lo) w ge
  have eh : h = -2 := by
    have b := same (N+2) (by unfold N;omega)
    have c := same (max (N+2) (h+N+4)) (by unfold N;omega)
    simp only [input,pair,absAt,N,decide_eq_decide] at b c
    omega
  subst h
  let z := stride p q 1 1
  let r := q+z
  have nil : Path M (input s p r) [] (input s p r) := .nil _
  have sy : synced a (input s p q) (input s p r) := by simp [synced,input,absAt]
  obtain ⟨_,L,v,_⟩ := splice (a:=0) (by omega) path nil sy w
  have one : join a (input s p q) (input s p r) = input s p r := by
    simp only [join,input,absAt,lo,↓reduceIte]
    congr 1
    funext i
    unfold joinT
    split
    · simp only [pair,decide_eq_decide,r]
      omega
    · rfl
  have two : join a (absAt (pair s (p+q) 2) (-2)) (input s p r) =
      absAt (pair s (p+q) (2+z)) (-2) := by
    simp only [join,input,absAt,show (-2:ℤ)<a by omega,↓reduceIte]
    congr 1
    funext i
    unfold joinT
    split
    · simp only [pair,decide_eq_decide]
      omega
    · rename_i hu
      have c := same i (by omega)
      simp only [input,pair,absAt,decide_eq_decide,r] at c ⊢
      omega
  rw [one,two] at v
  have stop := stretched (side:=false) g hp hq (by decide : 0<1) (by simp) (by decide : 0<1)
  simp only [initial,Bool.false_eq_true,↓reduceIte,input,rel_abs] at stop
  have result : run M (pair s p r) L.length = some (pair s (p+q) (2+z)) := by
    simpa only [input,rel_abs] using v.relative
  obtain ⟨i,b⟩ := stop
  obtain ⟨n,_,u⟩ := R.after (g.halt _) b result
  have := mono_output g (show 1 ≤ p+q by omega) (show 2 ≤ 2+z by omega) ⟨n,u⟩
  unfold z at *
  omega

#print axioms visible
end DoubleCuts

-- ===== Congestion =====
/- A pure state lower bound under a local restriction on the number
of boundary crossings. There is no restriction on time off these cuts. -/
namespace Directional
open Sesame7Cuts Finset
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {k q : ℕ} {M : Machine (Fin k)} {s f : Fin k}
variable {l : Log (Fin k)} {h : ℤ}

def shortCap (P R D : ℕ) :=
  ∑ n ∈ range D, P^(n/2)*(if n%2=0 then 1 else R)

def bank (P R D : ℕ) := max (4+shortCap P 0 D) (shortCap P R D)
def busy (q : ℕ) (l : Log (Fin k)) (D : ℕ) :=
  (range q).filter fun i => D ≤ countAt l i

lemma groupBound (g : Rules M s f) (pr : q.Prime) (p : Trip M s q h l)
    {P R : ℕ} (cp : capacity M ≤ P) (cr : 5 ≤ h → (rightStates M).card ≤ R)
    (D : ℕ) : (∑ n ∈ range D, (group q h l n).card) ≤ shortCap P R D := by
  apply sum_le_sum
  intro n _
  have hp : capacity M ^ (n/2) ≤ P ^ (n/2) := Nat.pow_le_pow_left cp _
  by_cases ev : n%2 = 0
  · have c := group_size g pr p false (n/2)
    simpa only [Bool.toNat_false,Bool.false_eq_true,add_zero,show 2*(n/2) = n by omega,ev,↓reduceIte,mul_one]
      using c.trans (Nat.mul_le_mul_right _ hp)
  · by_cases big : 5 ≤ h
    · have c := group_size g pr p true (n/2)
      simp only [Bool.toNat_true,show 2*(n/2)+1 = n by omega,↓reduceIte] at c
      rw [ite_eq_right ev]
      exact c.trans (Nat.mul_le_mul hp (cr big))
    · have zero : (group q h l n).card = 0 := by
        apply card_eq_zero.mpr
        apply eq_empty_iff_forall_notMem.mpr
        intro i hi
        have hx := (group_member hi).2.2
        have par := parAt p i
        unfold cut at par
        omega
      rw [zero]
      exact Nat.zero_le _

lemma membership (q : ℕ) (h : ℤ) (l : Log (Fin k)) (D : ℕ) :
    q ≤ (busy q l D).card + (exceptCuts q h).card +
      ∑ n ∈ range D, (group q h l n).card := by
  have atom (i : ℕ) : 1 ≤ (if D ≤ countAt l i then 1 else 0) +
      (if ¬ clean q h i then 1 else 0) +
      ∑ n ∈ range D, (if clean q h i ∧ countAt l i = n then 1 else 0) := by
    by_cases good : clean q h i
    · by_cases low : countAt l i < D
      · have hit := single_le_sum
          (f := fun n => if clean q h i ∧ countAt l i = n then (1:ℕ) else 0)
          (fun _ _ => Nat.zero_le _) (mem_range.mpr low)
        simp only [good,true_and,↓reduceIte] at hit ⊢
        omega
      · simp only [Nat.le_of_not_gt low,↓reduceIte];omega
    · simp [good]
  have tot := sum_le_sum (s:=range q) (fun i _ => atom i)
  simp only [sum_add_distrib,sum_const,card_range,smul_eq_mul,mul_one] at tot
  rw [sum_comm (s:=range q) (t:=range D)] at tot
  simp only [sum_boole,Nat.cast_id] at tot
  exact tot

theorem profileAll (g : Rules M s f) (pr : q.Prime) (p : Trip M s q h l)
    {P R : ℕ} (cp : capacity M ≤ P) (cr : (rightStates M).card ≤ R)
    (D : ℕ) : q ≤ (busy q l D).card + bank P R D := by
  have a := membership q h l D
  unfold bank
  by_cases big : 5 ≤ h
  · have b := groupBound g pr p cp (fun _ => cr) D
    rw [no_exceptions q h big] at a
    omega
  · have b := groupBound g pr p cp (R:=0) (fun hh => (big hh).elim) D
    have := exceptions q h
    omega

theorem statesFromCuts (g : Rules M s f) (pr : q.Prime) (p : Trip M s q h l)
    (D : ℕ) (thin : (busy q l D).card + bank 306 18 D < q) : 19 ≤ k := by
  by_contra bad
  have u : k ≤ 18 := by omega
  have cp : capacity M ≤ 306 := (cap_bound g).trans
    (Nat.mul_le_mul u (show k-1 ≤ 17 by omega))
  have cr : (rightStates M).card ≤ 18 :=
    (card_le_univ _).trans (by simpa using u)
  exact (not_le_of_gt thin) (profileAll g pr p cp cr D)

theorem local331 (g : Rules M s f) (p : Trip M s 331 h l)
    (thin : (busy 331 l 3).card < 6) : 19 ≤ k := by
  have b : bank 306 18 3 = 325 := by decide +kernel
  exact statesFromCuts g (by norm_num) p 3 (by rw [b];omega)

#print axioms local331

theorem local1000003 (g : Rules M s f) (p : Trip M s 1000003 h l)
    (thin : (busy 1000003 l 5).card < 900534) : 19 ≤ k := by
  have b : bank 306 18 5 = 99469 := by decide +kernel
  exact statesFromCuts g (by norm_num) p 5 (by rw [b];omega)

#print axioms local1000003

theorem local1000000007 (g : Rules M s f) (p : Trip M s 1000000007 h l)
    (thin : (busy 1000000007 l 7).card < 969562474) : 19 ≤ k := by
  have b : bank 306 18 7 = 30437533 := by decide +kernel
  exact statesFromCuts g primeBillion p 7 (by rw [b];omega)

#print axioms local1000000007

#print axioms profileAll
#print axioms statesFromCuts
end Directional

-- ===== Atlas =====
/-! The time budget on both blocks. We count all inner edges 1,...,p+q+2,
including the two edges incident with the separator. -/
namespace DoubleCuts
open Sesame7Cuts Directional Finset Excursion
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {k p q : ℕ} {M : Machine (Fin k)} {s f : Fin k}
         {h : ℤ} {l : Log (Fin k)} {a b i j : ℕ}
def x (i : ℕ) : ℤ := (i:ℤ)+1
def light (N : ℕ) (h : ℤ) (i : ℕ) : Prop :=
  x i ≤ h+N ∨ h+N+5 ≤ x i
instance (N : ℕ) (h : ℤ) (i : ℕ) : Decidable (light N h i) := by
  unfold light;infer_instance
def part (p i : ℕ) : Bool := decide (i ≤ p)
abbrev cost (l : Log (Fin k)) (i : ℕ) := (word (x i) l).length
def tier (p q : ℕ) (h : ℤ) (l : Log (Fin k)) (u : Bool) (n : ℕ) :=
  (range (p+q+2)).filter (fun i => part p i = u ∧ light (p+q) h i ∧ cost l i = n)
def exc (N : ℕ) (h : ℤ) := (range (N+2)).filter (fun i => ¬light N h i)

lemma par (path : Raise M s p q h l) (i : ℕ) :
    cost l i % 2 = 0 ↔ h < x i := by
  have pos : (input s p q).h < x i := by simp only [input,absAt,x];omega
  have v := parity path (x i)
  exact ⟨fun a => (v.mp a).mp pos,fun a => v.mpr ⟨fun _ => a,fun _ => pos⟩⟩

lemma zoneKey (s : Fin k) (hp : 2 ≤ p) (clean : light (p+q) h i) (lt : h < x i) :
    zone true (p+q-2) h (x i) =
    if (absAt (pair s (p+q) 2) h).t (x i) then 1 else 2 := by
  unfold light at clean
  simp only [zone,pair,absAt,↓reduceIte,decide_eq_true_eq]
  split_ifs <;> omega

lemma ordered (g : Rules M s f) (hp : 2 ≤ p) (hq : 2 ≤ q) (path : Raise M s p q h l)
    (hi : i < j) (hj : j < p+q+2) (side : part p i = part p j)
    (zz : zone true (p+q-2) h (x i) = zone true (p+q-2) h (x j))
    (same : word (x i) l = word (x j) l) : False := by
  have hh : x j=x i+(↑(j-i):ℤ) := by unfold x;omega
  rw [hh] at same zz
  have loc : band p q (part p i) (x i) (j-i) := by
    simp only [band,part,x,decide_eq_true_eq,decide_eq_decide] at side ⊢
    split <;> omega
  exact both g hp hq path loc (by omega) zz same

lemma distribution (g : Rules M s f) (hp : 2 ≤ p) (hq : 2 ≤ q) (path : Raise M s p q h l)
    (u odd : Bool) (d : ℕ) :
    (tier p q h l u (2*d+odd.toNat)).card ≤
      capacity M ^ d * (if odd then (rightStates M).card else 1) := by
  apply le_trans _ (book_size M odd d)
  apply card_le_card_of_injOn fun i =>
    (word (x i) l,tag ((absAt (pair s (p+q) 2) h).t (x i)) odd d)
  · intro i hi
    exact encodeLog path (by simp only [input,absAt,x];omega) odd d (mem_filter.mp hi).2.2.2
  intro i hi j hj e
  obtain ⟨eq,et⟩ := Prod.mk.inj e
  obtain ⟨mi,bi,ci,ei⟩ := mem_filter.mp hi
  obtain ⟨mj,bj,cj,ej⟩ := mem_filter.mp hj
  have ai := mem_range.mp mi
  have aj := mem_range.mp mj
  have same : zone true (p+q-2) h (x i) = zone true (p+q-2) h (x j) := by
    have pi := par path i
    have pj := par path j
    cases odd with
    | true =>
      simp only [Bool.toNat_true] at ei ej
      have li : x i ≤ h := by omega
      have lj : x j ≤ h := by omega
      simp [zone,li,lj]
    | false =>
      simp only [Bool.toNat_false] at ei ej
      rw [zoneKey s hp ci (by omega),zoneKey s hp cj (by omega)]
      have hd : 0 < d := by
        have hn := visible g hp hq path (a:=x i) (by unfold x;omega) (by unfold x;omega)
        have hz : cost l i ≠ 0 := fun a => hn (List.length_eq_zero_iff.mp a)
        omega
      simp [tag,hd] at et
      rw [et]
  exact le_antisymm
    (le_of_not_gt fun gt => ordered g hp hq path gt ai (bj.trans bi.symm) same.symm eq.symm)
    (le_of_not_gt fun lt => ordered g hp hq path lt aj (bi.trans bj.symm) same eq)

lemma exc_count (N : ℕ) (h : ℤ) : (exc N h).card ≤ 4 := by
  apply le_trans _ (card_range 4).le
  apply card_le_card_of_injOn fun i => (x i - h - N - 1).toNat
  · intro i hi
    have v := (mem_filter.mp hi).2
    unfold light at v
    apply mem_range.mpr
    dsimp only
    omega
  intro i hi j hj e
  have u := (mem_filter.mp hi).2
  have v := (mem_filter.mp hj).2
  unfold light x at u v
  simp only [x] at e
  omega

lemma noexc (N : ℕ) {h : ℤ} (hh : 2 ≤ h) : (exc N h).card = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro i hi
  obtain ⟨r,v⟩ := mem_filter.mp hi
  have := mem_range.mp r
  unfold light x at v
  omega

lemma total (N : ℕ) (l : Log (Fin k)) :
    (∑ i ∈ range N, cost l i) ≤ l.length := by
  induction l with
  | nil => simp [cost]
  | cons e l ih =>
    let A := (range N).filter fun i => e.1 = x i
    have ha : A.card ≤ 1 := by
      apply card_le_one.mpr
      intro i hi j hj
      have h := (mem_filter.mp hi).2
      have w := (mem_filter.mp hj).2
      unfold x at h w
      omega
    have plus (i : ℕ) : cost (e::l) i =
        cost l i + (if e.1 = x i then 1 else 0) := by
      unfold cost
      rw [word_cons]; split <;> simp
    simp only [plus,sum_add_distrib,List.length_cons]
    exact Nat.add_le_add ih (by rw [sum_boole]; simpa [A] using ha)

#print axioms distribution
end DoubleCuts

-- ===== Bills =====
namespace DoubleCuts
open Sesame7Cuts Directional Finset Excursion
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {k p q : ℕ} {M : Machine (Fin k)} {s f : Fin k}
         {h : ℤ} {l : Log (Fin k)}

def movedBy (N : ℕ) (h : ℤ) := min (N+2) h.toNat

lemma flank (path : Raise M s p q h l) (hh : 0 ≤ h) :
    (∑ i ∈ range (p+q+2), cost l i) + 2*(movedBy (p+q) h + 2) ≤ l.length := by
  let d := (h - (p:ℤ) - q - 2).toNat
  let a := movedBy (p+q) h + 2
  let top : ℤ := h + (p:ℤ) + q + 4
  have top0 : (input s p q).t top = false := by
    simp only [input,absAt,pair,top,decide_eq_false_iff_not]
    omega
  have top1 : (absAt (pair s (p+q) 2) h).t top = true := by
    simp only [absAt,pair,top,decide_eq_true_eq]
    omega
  have extra (i : ℕ) (hi : i ∈ range a) : 2 ≤ cost l (p+q+2+d+i) := by
    have hl : h < x (p+q+2+d+i) := by unfold d x;omega
    have hr : x (p+q+2+d+i) ≤ top := by
      have hf := mem_range.mp hi
      unfold a movedBy at hf
      unfold top d x
      omega
    have ev := (par path _).mpr hl
    have ne : cost l (p+q+2+d+i) ≠ 0 := by
      intro z
      have hx : (input s p q).h < x (p+q+2+d+i) := by simp only [input,absAt,x]; omega
      have same := Directional.untouched path hx (List.length_eq_zero_iff.mp z) hr
      rw [top0,top1] at same
      contradiction
    omega
  have ext := sum_le_sum (s := range a) extra
  simp only [sum_const,card_range,smul_eq_mul] at ext
  have all := total (p+q+2+d+a) l
  rw [sum_range_add,sum_range_add] at all
  change (∑ i ∈ range (p+q+2), cost l i) + 2*a ≤ l.length
  rw [mul_comm 2 a]
  omega

def allowance (P R D : ℕ) :=
  ∑ n ∈ range D, if n = 0 then 0 else credit D n * (P^(n/2) * (if n%2=0 then 1 else R))

lemma discount (g : Rules M s f) (hp : 2 ≤ p) (hq : 2 ≤ q) (path : Raise M s p q h l)
    {P R : ℕ} (cp : capacity M ≤ P) (cr : 1 ≤ h → (rightStates M).card ≤ R)
    (u : Bool) (D : ℕ) :
    (∑ n ∈ range D, credit D n * (tier p q h l u n).card) ≤ allowance P R D := by
  apply sum_le_sum
  intro n _
  by_cases z : n=0
  · subst n
    have zero : (tier p q h l u 0).card = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨mi,_,_,w⟩ := mem_filter.mp hi
      have := mem_range.mp mi
      exact visible g hp hq path (a:=x i) (by unfold x;omega) (by unfold x;omega)
        (List.length_eq_zero_iff.mp w)
    simp [zero]
  rw [ite_eq_right z]
  apply Nat.mul_le_mul_left
  have pow := Nat.pow_le_pow_left cp (n/2)
  by_cases ev : n%2 = 0
  · have c := distribution g hp hq path u false (n/2)
    simpa only [Bool.toNat_false,Bool.false_eq_true,add_zero,show 2*(n/2) = n by omega,ev,↓reduceIte,mul_one]
      using c.trans (Nat.mul_le_mul_right _ pow)
  · by_cases big : 1 ≤ h
    · have c := distribution g hp hq path u true (n/2)
      simp only [Bool.toNat_true,show 2*(n/2)+1 = n by omega,↓reduceIte] at c
      rw [ite_eq_right ev]
      exact c.trans (Nat.mul_le_mul pow (cr big))
    · have zero : (tier p q h l u n).card = 0 := by
        apply card_eq_zero.mpr
        apply eq_empty_iff_forall_notMem.mpr
        intro i hi
        have hx := (mem_filter.mp hi).2.2.2
        have par1 := par path i
        unfold x at par1
        omega
      rw [zero]
      exact Nat.zero_le _

def tariff (p q : ℕ) (h : ℤ) (l : Log (Fin k)) (u : Bool) (D i : ℕ) :=
  ∑ n ∈ range D, credit D n * (if part p i=u ∧ light (p+q) h i ∧ cost l i=n then 1 else 0)

lemma calcTariff (p q : ℕ) (h : ℤ) (l : Log (Fin k)) (u : Bool) (D : ℕ) :
    (∑ i ∈ range (p+q+2), tariff p q h l u D i) =
    (∑ n ∈ range D, credit D n * (tier p q h l u n).card) := by
  unfold tariff tier
  rw [sum_comm]
  simp only [← mul_sum,sum_boole,Nat.cast_id]

lemma coverage (path : Raise M s p q h l) {D U i : ℕ} (le : D ≤ U) :
    D ≤ cost l i + 2*(if x i ≤ h then 1 else 0) +
      U * (if ¬light (p+q) h i then 1 else 0) + tariff p q h l (part p i) D i := by
  by_cases good : light (p+q) h i
  · by_cases low : cost l i < D
    · have hit := single_le_sum
        (f := fun n => credit D n * (if part p i=part p i ∧
          light (p+q) h i ∧ cost l i=n then 1 else 0))
        (fun _ _ => Nat.zero_le _) (mem_range.mpr low)
      simp only [good,true_and,↓reduceIte,mul_one] at hit
      have even := par path i
      unfold tariff
      simp only [good,true_and,not_true_eq_false,↓reduceIte,mul_zero,add_zero]
      unfold credit at *
      split <;> omega
    · omega
  · simp only [good,not_false_eq_true,↓reduceIte,mul_one]
    omega

lemma both_charge (path : Raise M s p q h l) (D E : ℕ) :
    (p+1)*D+(q+1)*E ≤ (∑ i ∈ range (p+q+2), cost l i) + 2*movedBy (p+q) h +
      max D E * (exc (p+q) h).card +
      (∑ n ∈ range D, credit D n * (tier p q h l true n).card) +
      (∑ n ∈ range E, credit E n * (tier p q h l false n).card) := by
  have atom (i : ℕ) : (if i ≤ p then D else E) ≤
      cost l i + 2*(if x i ≤ h then 1 else 0) +
      max D E * (if ¬light (p+q) h i then 1 else 0) +
        tariff p q h l true D i + tariff p q h l false E i := by
    split
    · rename_i a
      have b := coverage path (i:=i) (le_max_left D E)
      rw [show part p i = true by simp [part,a]] at b
      omega
    · rename_i a
      have b := coverage path (i:=i) (le_max_right D E)
      rw [show part p i = false by simp [part,a]] at b
      omega
  have left : (∑ i ∈ range (p+q+2), if i ≤ p then D else E) = (p+1)*D+(q+1)*E := by
    rw [show p+q+2=p+1+(q+1) by omega,sum_range_add]
    rw [sum_congr (s₂:=range (p+1)) rfl (g:=fun _ => D) (by
      intro i hi;have := mem_range.mp hi;rw [ite_eq_left (by omega)])]
    rw [sum_congr (s₂:=range (q+1)) rfl (g:=fun _ => E) (by
      intro i hi;rw [ite_eq_right (by omega)])]
    simp
  have line : ((range (p+q+2)).filter fun i => x i ≤ h).card ≤ movedBy (p+q) h := by
    apply le_trans _ (card_range (movedBy (p+q) h)).le
    apply card_le_card
    intro i hi
    obtain ⟨a,b⟩ := mem_filter.mp hi
    have := mem_range.mp a
    apply mem_range.mpr
    unfold x at b
    unfold movedBy
    omega
  have t := sum_le_sum (s:=range (p+q+2)) (fun i _ => atom i)
  rw [left] at t
  simp only [sum_add_distrib,← mul_sum,sum_boole,Nat.cast_id,calcTariff] at t
  unfold exc
  omega

#print axioms both_charge
end DoubleCuts

-- ===== Invoice =====
namespace DoubleCuts
open Sesame7Cuts Directional Finset Excursion
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {k p q : ℕ} {M : Machine (Fin k)} {s f : Fin k}
         {h : ℤ} {l : Log (Fin k)}

lemma fewexc (N : ℕ) (hh : 1 ≤ h) : (exc N h).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨a,b⟩ := mem_filter.mp hi
  obtain ⟨c,d⟩ := mem_filter.mp hj
  have ai := mem_range.mp a
  have aj := mem_range.mp c
  unfold light x at b d
  omega

def surcharge (P R D E : ℕ) := max
  (4*max D E + allowance P 0 D + allowance P 0 E)
  (max D E + allowance P R D + allowance P R E - 4)

theorem chargeAll (g : Rules M s f) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (path : Raise M s p q h l)
    {P R : ℕ} (cp : capacity M ≤ P) (cr : (rightStates M).card ≤ R)
    (D E : ℕ) :
    (p+1)*D+(q+1)*E ≤ l.length + surcharge P R D E := by
  have amount := both_charge path D E
  unfold surcharge
  by_cases hh : 1 ≤ h
  · have f1 := flank path (by omega)
    have f2 := Nat.mul_le_mul_left (max D E) (fewexc (p+q) hh)
    have f3 := discount g hp hq path cp (fun _ => cr) true D
    have f4 := discount g hp hq path cp (fun _ => cr) false E
    omega
  · have f1 := total (p+q+2) l
    have f2 := Nat.mul_le_mul_left (max D E) (exc_count (p+q) h)
    rw [mul_comm _ 4] at f2
    have f3 := discount g hp hq path cp (R:=0) (fun a => (hh a).elim) true D
    have f4 := discount g hp hq path cp (R:=0) (fun a => (hh a).elim) false E
    have z : movedBy (p+q) h = 0 := by unfold movedBy;omega
    omega

theorem runCost (g : Rules M s f) (hp : 2 ≤ p) (hq : 2 ≤ q)
    {t : ℕ} (z : run M (pair s p q) t = some (pair s (p+q) 2))
    {P R : ℕ} (cp : capacity M ≤ P) (cr : (rightStates M).card ≤ R)
    (D E : ℕ) :
    (p+1)*D+(q+1)*E ≤ t + surcharge P R D E := by
  obtain ⟨l,y,path,len,relY⟩ := extract (x:=input s p q) (by simpa only [input,rel_abs] using z)
  have v : Raise M s p q y.h l := by
    unfold Raise
    rw [← relY,abs_rel]
    exact path
  rw [← len]
  exact chargeAll g hp hq v cp cr D E

theorem timeForStates (g : Rules M s f) (hp : 2 ≤ p) (hq : 2 ≤ q)
    {t : ℕ} (z : run M (pair s p q) t = some (pair s (p+q) 2))
    (D E : ℕ)
    (fast : t + surcharge 306 18 D E < (p+1)*D+(q+1)*E) : 19 ≤ k := by
  by_contra ne
  have u : k ≤ 18 := by omega
  have cp : capacity M ≤ 306 := (cap_bound g).trans
    (Nat.mul_le_mul u (show k-1 ≤ 17 by omega))
  have cr : (rightStates M).card ≤ 18 :=
    (card_le_univ _).trans (by simpa using u)
  exact (not_le_of_gt fast) (runCost g hp hq z cp cr D E)

/- A valid run of many successive stages. Formulated conditional only on
arriving at that stage. If a counterexample intervened earlier, the machine
would instead have to halt and the target would be unreachable. -/
theorem ladder (g : Rules M s f) (hp : 2 ≤ p)
    {P R : ℕ} (cp : capacity M ≤ P) (cr : (rightStates M).card ≤ R)
    (D E j : ℕ) {t : ℕ}
    (z : run M (pair s p 2) t = some (pair s (p+2*j) 2)) :
    j*(p+j)*D + j*3*E ≤ t + j*surcharge P R D E := by
  induction j generalizing t with
  | zero => simp
  | succ j ih =>
    rcases PairOrder.march g (show 1 ≤ p by omega) j with ⟨m,le,halt⟩|pre
    · obtain ⟨x,r⟩ := halt
      obtain ⟨i,_,w⟩ := Sesame7Cuts.R.after (g.halt _) r z
      have := mono_output g (show 1 ≤ p+2*(j+1) by omega) le_rfl ⟨i,w⟩
      omega
    rcases PairOrder.nextOrStop g (show 1 ≤ p+2*j by omega) le_rfl with halt|step
    · obtain ⟨x,r⟩ := pre.trans halt
      obtain ⟨i,_,w⟩ := Sesame7Cuts.R.after (g.halt _) r z
      have := mono_output g (show 1 ≤ p+2*(j+1) by omega) le_rfl ⟨i,w⟩
      omega
    obtain ⟨x,r⟩ := pre
    obtain ⟨y,w⟩ := step
    rw [show p+2*(j+1)=p+2*j+2 by omega] at z
    have ht := PairOrder.distinctTime g (by omega : 1 ≤ p+2*j+2) le_rfl z
      (show run M (pair s p 2) (x+y) = _ by rw [run_add,r];exact w)
    have a := ih r
    have b := runCost g (by omega : 2 ≤ p+2*j) le_rfl w cp cr D E
    rw [ht,show (j+1)*(p+(j+1))*D + (j+1)*3*E =
      j*(p+j)*D+j*3*E + ((p+2*j+1)*D+(2+1)*E) by ring,
      add_mul (a:=j) (b:=1),one_mul]
    omega

theorem stress {t : ℕ} (g : Rules M s f)
    (z : run M (pair s 2 2) t = some (pair s 2000002 2))
    (fast : t < 5805958000000) : 19 ≤ k := by
  by_contra ne
  have u : k ≤ 18 := by omega
  have cp : capacity M ≤ 306 := (cap_bound g).trans
    (Nat.mul_le_mul u (show k-1 ≤ 17 by omega))
  have cr : (rightStates M).card ≤ 18 :=
    (card_le_univ _).trans (by simpa using u)
  have hz := ladder g (p:=2) le_rfl cp cr 6 2 1000000 z
  have he : surcharge 306 18 6 2=194060 := by decide +kernel
  rw [he] at hz
  omega

#print axioms stress
#print axioms runCost
#print axioms timeForStates
#print axioms ladder
end DoubleCuts

-- ===== Front =====
/-! A rank argument over different inputs. At the very first visit
to a fresh position, all the information about the prefix that can
affect future tests is in the state and the tape behind the head. -/
namespace Fresh
open Sesame7Cuts Excursion
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {σ : Type} {M : Machine σ} {s f : σ} {p q a b : ℕ}
         {x y z : Point σ} {l : Log σ} {i : ℤ}

def paint (i : ℤ) (x : Point σ) (t : Tape) : Point σ := ⟨x.q,x.h,joinT i x.t t⟩

lemma liftJump (e : Jump M x y) (hi : x.h < i) (t : Tape) :
    Jump M (paint i x t) (paint i y t) := by
  obtain ⟨w,r,hc,hs,h⟩ := e
  refine ⟨w,r,?_,hs,?_⟩
  · simpa only [cell,paint,joinT,hi,↓reduceIte] using hc
  intro j
  by_cases a : j < i
  · simp only [paint,joinT,a,h,↓reduceIte]
  · simp [paint,joinT,a,show j ≠ x.h by omega]

lemma first (path : Path M x l z) (hx : x.h < i) {r : σ} {tail : List σ}
    (w : word i l = r::tail) :
    ∃ y u, y.h = i ∧ y.q = r ∧ Path M y u z ∧ word i u = tail ∧
      ∀ t, R M (rel (paint i x t)) (rel (paint i y t)) := by
  induction path with
  | nil => simp at w
  | @more x m z l e path ih =>
    rw [word_cons] at w
    split at w
    · rename_i h
      obtain ⟨er,et⟩ := List.cons.inj w
      have loc := e.over h
      exact ⟨m,l,by omega,er,path,et,fun t => ⟨1,(liftJump e hx t).relative⟩⟩
    · rename_i h
      obtain ⟨y,u,hi,hr,p,v,go⟩ := ih ((e.away h).mp hx) w
      exact ⟨y,u,hi,hr,p,v,fun t =>
        (show R M (rel (paint i x t)) (rel (paint i m t)) from
          ⟨1,(liftJump e hx t).relative⟩).trans (go t)⟩

def trial (y : Point σ) (tail : Tape) : Config σ := (y.q,joinT 0 (rel y).2 tail)
def Test (M : Machine σ) (s : σ) (p q a : ℕ) (y : Point σ) : Prop :=
  ∀ p' q' : ℕ, ∀ t : Tape,
    (∀ i : ℤ, i < a → (pair s p' q').2 i = (pair s p q).2 i) →
    (∀ i : ℤ, 0 ≤ i → (pair s p' q').2 (i+a) = t i) →
    R M (pair s p' q') (trial y t)

lemma exposed (path : Path M (input s p q) l z) (ha : 0 < a)
    {r : σ} {tail : List σ} (w : word a l = r::tail) :
    ∃ y u, y.h = (a:ℤ) ∧ y.q = r ∧ Path M y u z ∧ word a u = tail ∧ Test M s p q a y := by
  obtain ⟨m,u,hi,hr,t,v,go⟩ := first path (by simp only [input,absAt];omega) w
  refine ⟨m,u,hi,hr,t,v,?_⟩
  intro b c w left right
  have h := go (pair s b c).2
  have one : rel (paint a (input s p q) (pair s b c).2) = pair s b c := by
    change (_,_) = (_,_)
    congr 1
    funext i
    simp only [paint,input,absAt,joinT,sub_zero,add_zero]
    split
    · exact (left _ (by assumption)).symm
    · rfl
  have two : rel (paint a m (pair s b c).2) = trial m w := by
    change (_,_) = (_,_)
    congr 1
    funext i
    simp only [rel,paint,joinT,hi]
    split_ifs <;> first | rfl | apply right;omega | omega
  rwa [one,two] at h

def bare (y : Point σ) := ∀ i : ℤ, i < 0 → (rel y).2 i = false

lemma still (p : Path M x l y) (hx : i ≤ x.h) (w : word i l = [])
    {j : ℤ} (hj : j < i) : x.t j = y.t j := by
  induction p with
  | nil => rfl
  | @more x m y l e _ ih =>
    rw [word_cons] at w
    split at w
    · contradiction
    · rename_i hn
      have b : i ≤ m.h := by
        have z := (e.away hn)
        unfold synced at z
        omega
      exact (e.same (show j ≠ x.h by omega)).symm.trans (ih b w)

lemma erased {k : ℕ} {M1 : Machine (Fin k)} {s1 r : Fin k} {l1 : Log (Fin k)} {h : ℤ}
    (path : DoubleCuts.Raise (k:=k) M1 s1 p q h l1)
    (ha : 0 < a) (w : word a l1 = [r]) :
    ∃ y, y.q = r ∧ bare y ∧ Test M1 s1 p q a y := by
  obtain ⟨y,u,hi,hr,t,v,go⟩ := exposed path ha w
  have ends : (a:ℤ) ≤ h := by
    have start : (input s1 p q).h < (a:ℤ) := by simp only [input,absAt];omega
    have b := Directional.parity path a
    simp only [w,List.length_singleton,start,absAt,true_iff] at b
    omega
  refine ⟨y,hr,?_,go⟩
  intro i hi'
  change y.t (i+y.h)=false
  rw [still t (le_of_eq hi.symm) v (by omega)]
  simp only [absAt,pair,decide_eq_false_iff_not]
  omega

#print axioms exposed
#print axioms erased
end Fresh

-- ===== Recall =====
namespace Fresh
open Sesame7Cuts Excursion
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {σ : Type} {M : Machine σ} {s f : σ} {p q a b K : ℕ} {y z : Point σ} {u : Bool}

def before (p a : ℕ) := decide (a ≤ p+1)
def Tail (u : Bool) (K : ℕ) : Tape :=
  fun i => decide ((0 ≤ i ∧ i ≤ (K.factorial:ℤ)+6) ∧ (u=false ∨ i≠3))

def witness (M : Machine σ) (s : σ) (u : Bool) (a : ℕ) (y : Point σ) : Prop :=
  ∃ p q, 1 ≤ p ∧ 2 ≤ q ∧ a ≤ p+q+3 ∧ before p a = u ∧ Test M s p q a y

lemma kill (g : Rules M s f) (hp : 1 ≤ p) (hq : 2 ≤ q)
    (eq : p+q=a+K.factorial+4) (front : p ≤ a+2) (big : a+4 ≤ K) :
    R M (pair s p q) (out f (a+K.factorial+4)) := by
  rw [←eq]
  apply end_of_no_pair g hp hq
  intro i j hi pair pr
  let d := a+4-i
  have hd : 2 ≤ d := by unfold d;omega
  have up : d ≤ K := by unfold d;omega
  have e : j = K.factorial + d := by unfold d;omega
  have h : d ∣ j := by rw [e]; exact dvd_add (Nat.dvd_factorial (by omega) up) dvd_rfl
  exact Nat.not_prime_of_dvd_of_lt h hd (by have := Nat.factorial_pos K;omega) pr.2

/-- A common, compulsory distinguishing suffix. -/
lemma experiment (g : Rules M s f) (w : witness M s u a y) (big : a+4 ≤ K) :
    R M (trial y (Tail u K)) (out f (a+K.factorial+4)) := by
  obtain ⟨p,q,hp,hq,atMost,e,v⟩ := w
  let b := if u then a+2 else p
  let c := a+K.factorial+4-b
  have hb : 1 ≤ b := by unfold b;split <;> omega
  have ub : b ≤ a+2 := by
    unfold b
    split
    · exact le_rfl
    · rename_i h
      rw [←e] at h
      simp [before] at h
      omega
  have hc : 2 ≤ c := by unfold c;omega
  have sum : b+c=a+K.factorial+4 := by unfold c;omega
  have stop := kill g hb hc sum ub big
  have r : R M (pair s b c) (trial y (Tail u K)) := by
    apply v
    · intro i hi
      subst u
      simp only [b,before,decide_eq_true_eq,pair,decide_eq_decide,c]
      split_ifs <;> omega
    · intro i hi
      subst u
      simp only [b,before,decide_eq_true_eq,decide_eq_false_iff_not,pair,Tail,decide_eq_decide,c]
      split_ifs <;> omega
  obtain ⟨t,x⟩ := stop
  obtain ⟨m,z⟩ := r
  obtain ⟨j,_,jz⟩ := R.after (g.halt _) x z
  exact ⟨j,jz⟩

theorem offset (g : Rules M s f) (w : witness M s u a y) (w' : witness M s u b z)
    (state : y.q = z.q) (left : ∀ i, i < 0 → (rel y).2 i = (rel z).2 i) : a=b := by
  let K := a+b+4
  have r := experiment g w (show a+4 ≤ K by unfold K;omega)
  have t := experiment g w' (show b+4 ≤ K by unfold K;omega)
  have eq : trial y (Tail u K) = trial z (Tail u K) := by
    unfold trial
    rw [state]
    congr 1
    funext i
    unfold joinT
    split
    · exact left i (by assumption)
    · rfl
  rw [eq] at r
  have := out_inj (r.unique t (g.halt _) (g.halt _))
  omega

lemma blank (s : σ) : bare (input s 2 2) := by
  intro i h
  simp only [input,rel_abs,pair,decide_eq_false_iff_not]
  omega

lemma source (M : Machine σ) (s : σ) : witness M s true 0 (input s 2 2) := by
  refine ⟨2,2,by decide,le_rfl,by decide,rfl,?_⟩
  intro p q t left right
  refine ⟨0,?_⟩
  have h : trial (input s 2 2) t = pair s p q := by
    unfold trial
    congr 1
    funext i
    unfold joinT
    split
    · rename_i a
      simpa only [pair,input,rel_abs] using (left i (by omega)).symm
    · rename_i a
      simpa only [Nat.cast_zero,add_zero,pair] using (right i (by omega)).symm
  rw [h];rfl

lemma notSource (g : Rules M s f) (w : witness M s true a y) (ha : 0<a)
    (b : bare y) : y.q ≠ s := by
  intro e
  have off := offset g w (source M s) e
    (fun i hi => (b i hi).trans ((blank s) i hi).symm)
  omega

lemma notStop (g : Rules M s f) (w : witness M s true a y) (ha : 2 ≤ a)
    (b : bare y) : y.q ≠ f := by
  intro e
  obtain ⟨p,q,hp,hq,_,side,h⟩ := w
  simp only [before,decide_eq_true_eq] at side
  let K := a+4
  let c := K.factorial+5
  let t : Tape := fun i => decide (1 ≤ i ∧ i ≤ (c:ℤ)+1)
  have r : R M (pair s (a-1) c) (trial y t) := by
    apply h
    · intro i hi
      simp only [pair,decide_eq_decide]
      omega
    · intro i hi
      simp only [t,pair,decide_eq_decide]
      omega
  have stop := kill g (by omega : 1 ≤ a-1) (show 2 ≤ c by unfold c;omega)
    (show a-1+c=a+K.factorial+4 by unfold c;omega) (by omega) le_rfl
  have hi : (M f).1 = none := by simpa [step,out] using g.halt 0
  have endp : step M (trial y t) = none := by
    simp [step,trial,e,t,joinT,hi]
  have eq := r.unique stop endp (g.halt _)
  have wrong := congrArg (fun z : Config σ => z.2 (-1)) eq
  have bz := b (-1) (by decide)
  simp [trial,joinT,bz,out] at wrong

#print axioms offset
#print axioms notSource
#print axioms notStop
end Fresh

-- ===== TwoKeys =====
/-! Communication across different executions. A first visit on the
far side of the separator determines TWO integers, the absolute cut
and (at least) the number of primes in the left range. Both distinctions
are forced by legal continuations of the same prefix. -/
namespace Fresh
open Sesame7Cuts Excursion
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {σ : Type} {M : Machine σ} {s f : σ} {p q a b K c : ℕ} {y z : Point σ}

def behind (M : Machine σ) (s : σ) (p a : ℕ) (y : Point σ) : Prop :=
  ∃ q, 1 ≤ p ∧ 2 ≤ q ∧ p+2 ≤ a ∧ a ≤ p+q+3 ∧ Test M s p q a y

lemma back (w : behind M s p a y) : witness M s false a y := by
  obtain ⟨q,u,v,k,r,h⟩ := w
  exact ⟨p,q,u,v,r,by simp [before];omega,h⟩

lemma oneTail (w : behind M s p a y) (large : a+2 ≤ K) :
    R M (pair s p (K-p)) (trial y (fun i => decide (i+a ≤ (K:ℤ)+2))) := by
  obtain ⟨q,hp,hq,lo,hi,t⟩ := w
  apply t
  · intro i ha
    simp only [pair,decide_eq_decide]
    omega
  · intro i ha
    simp only [pair,decide_eq_decide]
    omega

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

lemma losing {r : ℕ} (g : Rules M s f) (hp : 1 ≤ p) (lt : p<c) (hr : r.Prime)
    (clear : ∀ j, r < j → j ≤ r+c → ¬ j.Prime) :
    R M (pair s p (c+r-p)) (out f (c+r)) := by
  have := hr.two_le
  have eq : p+(c+r-p)=c+r := by omega
  have e := end_of_no_pair g hp (show 2 ≤ c+r-p by omega)
    (fun i j h k v => clear j (by omega) (by omega) v.2)
  rwa [eq] at e

theorem separates (g : Rules M s f) (w : behind M s p a y) (v : behind M s b a z)
    (state : y.q=z.q) (same : ∀ i, i < 0 → (rel y).2 i=(rel z).2 i)
    (lo : p<c) (hi : c ≤ b) (hc : c.Prime) : False := by
  obtain ⟨r,hr,pr,clear⟩ := gap c (a+2)
  let N := c+r
  let t : Tape := fun i => decide (i+a ≤ (N:ℤ)+2)
  have eq : trial y t = trial z t := by
    unfold trial
    rw [state]
    congr 1
    funext i
    unfold joinT
    split
    · exact same i (by assumption)
    · rfl
  have big : a+2 ≤ N := by unfold N;omega
  have rz : R M (pair s b (N-b)) (trial z t) := oneTail v big
  have ry : R M (pair s p (N-p)) (trial y t) := oneTail w big
  rw [←eq] at rz
  obtain ⟨_,hp,_,_,_,_⟩ := w
  obtain ⟨_,_,_,ab,_,_⟩ := v
  obtain ⟨m,stop⟩ := losing g hp lo pr clear
  obtain ⟨x,hx⟩ := ry
  obtain ⟨u,_,hu⟩ := R.after (g.halt _) stop hx
  obtain ⟨h,endp⟩ := rz.trans (show R M (trial y t) (out f N) from ⟨u,hu⟩)
  have eqN : b+(N-b)=N := by omega
  have win := winner g hc hi (show 2 ≤ N-b by omega)
    (by rw [eqN,show N-c=r by unfold N;omega];exact pr)
  rw [eqN] at win
  obtain ⟨o,ho⟩ := win
  obtain ⟨_,_,he⟩ := R.after (g.halt _) endp ho
  have := mono_output g (by omega : 1 ≤ N) le_rfl ⟨_,he⟩
  omega

theorem twoKeys (g : Rules M s f) (w : behind M s p a y) (v : behind M s q b z)
    (state : y.q=z.q) (same : ∀ i, i < 0 → (rel y).2 i=(rel z).2 i) :
    a=b ∧ ∀ c, Nat.Prime c → (c ≤ p ↔ c ≤ q) := by
  have eq := offset g (back w) (back v) state same
  subst b
  refine ⟨rfl,fun c hc => ⟨?_,?_⟩⟩
  · intro h
    by_contra! h'
    exact separates g v w state.symm (fun i x => (same i x).symm) h' h hc
  · intro h
    by_contra! h'
    exact separates g w v state same h' h hc

theorem primeKeys (g : Rules M s f) (w : behind M s p a y) (v : behind M s q b z)
    (state : y.q=z.q) (same : ∀ i, i < 0 → (rel y).2 i=(rel z).2 i)
    (hp : Nat.Prime p) (hq : Nat.Prime q) : (p,a)=(q,b) := by
  obtain ⟨e,t⟩ := twoKeys g w v state same
  exact Prod.ext (le_antisymm ((t p hp).mp le_rfl) ((t q hq).mpr le_rfl)) e

#print axioms twoKeys
#print axioms primeKeys
end Fresh

-- ===== Mass =====
/-! The sum of the two final masses is conserved under a reciprocal splice.
Neither final head needs be fixed, and the two halting times may differ. -/
namespace MassRank
open Sesame7Cuts Excursion TerminalRank Finset
set_option autoImplicit false
set_option maxHeartbeats 2200000

variable {σ : Type} {M : Machine σ} {s f : σ} {p q n m i j : ℕ}
         {x y : Point σ} {a : ℤ} {u : Config σ}

lemma finalShape (g : Rules M s f) (hp : 1 ≤ p) (hq : 2 ≤ q)
    (endp : run M (pair s p q) n = some u) (halt : step M u = none) :
    ∃ m ≥ p+q, u = out f m := by
  induction n using Nat.strong_induction_on generalizing p q with
  | ind n ih =>
    by_cases he : p=1
    · subst p
      exact ⟨q+1,by omega,R.unique ⟨n,endp⟩ (g.unit q hq).r halt (g.halt _)⟩
    have step1 := g.update p q (by omega) hq
    by_cases win : p.Prime ∧ q.Prime
    · obtain ⟨t,ht,e⟩ := step1.1 win
      obtain ⟨z,eq,r⟩ := R.after halt endp e
      obtain ⟨m,gt,form⟩ := ih z (by omega) (show 1 ≤ p+q by omega) le_rfl r
      exact ⟨m,by omega,form⟩
    · obtain ⟨t,ht,e⟩ := step1.2 win
      obtain ⟨z,eq,r⟩ := R.after halt endp e
      obtain ⟨m,gt,form⟩ := ih z (by omega) (show 1 ≤ p-1 by omega)
        (show 2 ≤ q+1 by omega) r
      exact ⟨m,by omega,form⟩

def strip (x : Point σ) (n : ℕ) : Finset ℤ :=
  insert (x.h-1) (Icc (x.h+1) (x.h+n))

def mass (A : Finset ℤ) (x : Point σ) := ∑ i ∈ A, if x.t i then 1 else 0

lemma weigh (e : rel x = out f n) {A : Finset ℤ} (sub : strip x n ⊆ A) :
    mass A x = n+1 := by
  have bits (j : ℤ) := congrFun (Prod.mk.inj e).2 (j-x.h)
  have fil : A.filter (fun j => x.t j = true) = strip x n := by
    ext j
    have h : x.t j = true ↔ j ∈ strip x n := by
      have b := bits j
      simp only [sub_add_cancel] at b
      rw [b]
      simp only [strip,mem_insert,mem_Icc,decide_eq_true_eq]
      omega
    exact mem_filter.trans ((and_iff_right_of_imp (fun e => sub (h.mp e))).trans h)
  unfold mass
  rw [sum_boole,fil]
  have ne : x.h-1 ∉ Icc (x.h+1) (x.h+n) := by simp [mem_Icc]
  rw [strip,card_insert_of_notMem ne,Int.card_Icc]
  simp

lemma balance (A : Finset ℤ) (x y : Point σ) (a : ℤ) :
    mass A (join a x y) + mass A (join a y x) = mass A x + mass A y := by
  unfold mass
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have left (x y : Point σ) : (join a x y).t i = joinT a x.t y.t i := by
    unfold join;split <;> rfl
  rw [left,left,joinT,joinT]
  split <;> omega

theorem conserve (xx : rel x = out f n) (yy : rel y = out f m)
    (xy : rel (join a x y) = out f i) (yx : rel (join a y x) = out f j) :
    i+j = n+m := by
  let A := strip x n ∪ strip y m ∪ strip (join a x y) i ∪ strip (join a y x) j
  have h := balance A x y a
  rw [weigh xx (by unfold A;grind),weigh yy (by unfold A;grind),
      weigh xy (by unfold A;grind),weigh yx (by unfold A;grind)] at h
  omega

#print axioms conserve
end MassRank

-- ===== Rectangle =====
/-! Acceptance is arrival at the precise *first possible* output H(N).
Two acceptances with the same transcript yield both cross acceptances.
This implication is essential: mere halting of the hybrids would not
suffice. Their two output sizes are forced by the conserved total. -/
namespace MassRank
open Sesame7Cuts Excursion TerminalRank
set_option autoImplicit false
set_option maxHeartbeats 2500000
variable {σ : Type} {M : Machine σ} {s f : σ} {p r N Q : ℕ}
         {x y : Point σ} {a : ℤ} {u : List σ}

def accept (M : Machine σ) (s f : σ) (p N : ℕ) : Prop :=
  R M (pair s p (N-p)) (out f N)

def ticket (M : Machine σ) (s f : σ) (a : ℤ) (p N : ℕ) (u : List σ) : Prop :=
  ∃ l x, Path M (input s p (N-p)) l x ∧ rel x = out f N ∧ word a l = u

lemma receipt (v : accept M s f p N) (a : ℤ) : ∃ u, ticket M s f a p N u := by
  obtain ⟨n,r⟩ := v
  obtain ⟨l,y,H,_,e⟩ := extract (x:=input s p (N-p)) (by simpa [input,rel_abs] using r)
  exact ⟨_,l,y,H,e,rfl⟩

lemma upper (g : Rules M s f) (hp : 1 ≤ p) (high : p+2 ≤ N) :
    accept M s f p N ↔ ∀ i : ℕ, i.Prime → i ≤ p → ¬(N-i).Prime := by
  have hq : 2 ≤ N-p := by omega
  have eq : p+(N-p)=N := by omega
  constructor
  · rintro ⟨t,e⟩ i pr sm more
    have win := Fresh.winner g pr sm hq (by rw [eq];exact more)
    rw [eq] at win
    obtain ⟨w,y⟩ := win
    obtain ⟨j,_,r⟩ := R.after (g.halt N) e y
    have := mono_output g (show 1 ≤ N by omega) le_rfl ⟨j,r⟩
    omega
  · intro none
    have lose := end_of_no_pair g hp hq (fun i j l h v =>
      none i v.1 l ((show j=N-i by omega) ▸ v.2))
    rw [eq] at lose
    exact lose

lemma inputJoin (s : σ) (x1 : (p:ℤ)+2 ≤ a) (x2 : a ≤ (N:ℤ)+2)
    (y1 : (r:ℤ)+2 ≤ a) (y2 : a ≤ (Q:ℤ)+2) :
    join a (input s p (N-p)) (input s r (Q-r)) = input s p (Q-p) := by
  have lo : (input s p (N-p)).h < a := by simp only [input,absAt];omega
  rw [join,ite_eq_left lo]
  simp only [input,absAt]
  congr 1
  funext i
  unfold joinT
  split <;> simp only [pair,decide_eq_decide] <;> omega

lemma half (g : Rules M s f) (hp : 1 ≤ p) (hpq : p+2 ≤ Q)
    (x1 : (p:ℤ)+2 ≤ a) (x2 : a ≤ (N:ℤ)+2)
    (y1 : (r:ℤ)+2 ≤ a) (y2 : a ≤ (Q:ℤ)+2)
    {l t : Log σ} (A : Path M (input s p (N-p)) l x)
    (B : Path M (input s r (Q-r)) t y)
    (ex : rel x = out f N) (ey : rel y = out f Q)
    (same : word a l = word a t) :
    ∃ m ≥ Q, rel (join a x y) = out f m ∧ R M (pair s p (Q-p)) (out f m) := by
  have start : synced a (input s p (N-p)) (input s r (Q-r)) := by
    simp [synced,input,absAt]
  obtain ⟨h,L,z,_⟩ := splice (a:=0) (by omega) A B start same
  rw [inputJoin s x1 x2 y1 y2] at z
  have v := z.relative
  simp only [input,rel_abs] at v
  have st := preserve h (by rw [ex]; exact g.halt _) (by rw [ey]; exact g.halt _)
  obtain ⟨m,lo,e⟩ := finalShape g hp (by omega : 2 ≤ Q-p) v st
  exact ⟨m,by omega,e,L.length,by rw [v,e]⟩

theorem rectangle (g : Rules M s f) (hp : 1 ≤ p) (hr : 1 ≤ r)
    (x1 : (p:ℤ)+2 ≤ a) (x2 : a ≤ (N:ℤ))
    (y1 : (r:ℤ)+2 ≤ a) (y2 : a ≤ (Q:ℤ))
    (X : ticket M s f a p N u) (Y : ticket M s f a r Q u) :
    accept M s f p Q ∧ accept M s f r N := by
  obtain ⟨l,x,A,ex,eu⟩ := X
  obtain ⟨t,y,B,ey,ev⟩ := Y
  obtain ⟨i,le1,E,U⟩ := half g hp (by omega : p+2 ≤ Q) x1 (by omega) y1 (by omega)
    A B ex ey (eu.trans ev.symm)
  obtain ⟨j,le2,F,V⟩ := half g hr (by omega : r+2 ≤ N) y1 (by omega) x1 (by omega)
    B A ey ex (ev.trans eu.symm)
  have sum := conserve ex ey E F
  rw [show i=Q by omega] at U
  rw [show j=N by omega] at V
  exact ⟨U,V⟩

#print axioms upper
#print axioms rectangle
end MassRank

-- ===== Seam =====
/- Sesame7, discussion #9250 comment 20678728, Apache-2.0.
Modified below: keep the actual word on the seam, for
a disjoint rectangle partition. -/
namespace MassRank
open Sesame7Cuts Excursion
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {σ : Type} {M : Machine σ} {a b : ℤ} {x y u v : Point σ}

theorem seam {l r : Log σ} (p : Path M x l y) (q : Path M u r v)
    (s : synced b x u) (c : word b l = word b r) :
    synced b y v ∧ ∃ t, Path M (join b x u) t (join b y v) ∧ word b t = word b l ∧ t.length ≤ l.length+r.length := by
  suffices ∀ N : ℕ, l.length + r.length ≤ N →
      synced b y v ∧ ∃ t, Path M (join b x u) t (join b y v) ∧ word b t = word b l ∧ t.length ≤ l.length+r.length from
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
        have hn := d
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
      · have hx := mt s.mp hu
        obtain ⟨hs,_⟩ := e.right x hx hu (mt sm.mpr hu) (by omega : b-1 < b)
        have hh : (ed (join b x u) (join b x m)).1 ≠ b := by
          simpa only [ed,join,ite_eq_right hx] using d
        exact ⟨_, .more hs g,by simpa [word_cons,hh] using w,by simp;omega⟩
    rcases stopL with ⟨rfl,rfl⟩ | ⟨m,L,rfl,e,f,d⟩ <;>
      rcases stopR with ⟨rfl,rfl⟩ | ⟨n,R,rfl,i,j,k⟩
    · exact ⟨s, [], .nil _, rfl,le_refl _⟩
    · simp [word_cons,k] at c
    · simp [word_cons,d] at c
    · simp only [word_cons,d,k,↓reduceIte,List.cons.injEq] at c
      obtain ⟨sm,hs,hh⟩ := e.meet i s d k c.1
      obtain ⟨hv,t,g,w,small⟩ := ih (L.length+R.length) (by simp at bound; omega) f j sm c.2 le_rfl
      have same : (ed (join b x u) (join b m n)).2 = (ed x m).2 := by
        have eq : m.q = n.q := c.1
        simp only [ed,join]
        split <;> simp [eq]
      exact ⟨hv,_, .more hs g,by simp [word_cons,hh,same,d,w],by simp;omega⟩

#print axioms seam
end MassRank

-- ===== Channel =====
/-!
A communication matrix with a movable cut. Its left datum specifies
(p,a), its right datum is d >= 0, and the total is N = a+d. A certificate
is the entire crossing sequence in coordinates centered on this cut.
-/
namespace Channel
open Sesame7Cuts Excursion TerminalRank MassRank
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {σ : Type} {M : Machine σ} {s f : σ} {p a r b d e : ℕ}
    {x y z : Point σ} {l w : Log σ} {u v : List σ}

def face (s : σ) (p a d : ℕ) := tr (-(a:ℤ)) (input s p (a+d-p))
def label (M : Machine σ) (s f : σ) (p a d : ℕ) (u : List σ) : Prop :=
  ∃ l x, Path M (face s p a d) l x ∧ rel x = out f (a+d) ∧ word 0 l = u

lemma getFace (s : σ) (p a d : ℕ) : rel (face s p a d) = pair s p (a+d-p) := by
  simp only [face,trRel,input,rel_abs]

lemma cutJoin (s : σ) (hl : p+2 ≤ a) (hr : r+2 ≤ b) :
    join 0 (face s p a d) (face s r b e) = face s p a e := by
  have lo : (face s p a d).h < 0 := by simp [face,input,absAt,tr];omega
  rw [join,ite_eq_left lo]
  simp only [face,tr,input,absAt]
  congr 1
  funext j
  unfold joinT
  split <;> simp only [pair,decide_eq_decide] <;> omega

lemma deterministic (U : Jump M x y) (V : Jump M x z) : y=z := by
  obtain ⟨i,j,c,h,t⟩ := U
  obtain ⟨i',j',c',h',t'⟩ := V
  obtain ⟨rfl,b⟩ := Prod.mk.inj (Option.some.inj (c.symm.trans c'))
  obtain ⟨rfl,b⟩ := Prod.mk.inj b
  have th : y.t = z.t := funext fun i => (t i).trans (t' i).symm
  have hh := h.trans h'.symm
  cases y; cases z; simp_all

lemma pathLog (U : Path M x l y) (V : Path M x w z)
    (S : step M (rel y)=none) (T : step M (rel z)=none) : l=w := by
  induction U generalizing w with
  | nil =>
    cases V with
    | nil => rfl
    | more e _ => have c := e.relative;rw [S] at c;contradiction
  | @more x m y l E _ ih =>
    cases V with
    | nil => have c := E.relative;rw [T] at c;contradiction
    | more e p =>
      cases deterministic E e
      rw [ih p S]

lemma unique (g : Rules M s f) (A : label M s f p a d u)
    (B : label M s f p a d v) : u=v := by
  obtain ⟨l,x,h,e,rfl⟩ := A
  obtain ⟨w,y,h',e',rfl⟩ := B
  rw [pathLog h h' (by rw [e];exact g.halt _) (by rw [e'];exact g.halt _)]

lemma test : accept M s f p (a+d) ↔ ∃ u, label M s f p a d u := by
  constructor
  · rintro ⟨n,H⟩
    obtain ⟨l,x,P,_,E⟩ := extract (x:=face s p a d) (by rw [getFace];exact H)
    exact ⟨_,l,x,P,E,rfl⟩
  · rintro ⟨u,l,x,P,E,_⟩
    have z := P.relative
    rw [getFace,E] at z
    exact ⟨l.length,z⟩

lemma half (g : Rules M s f) (hp : 1 ≤ p)
    (hl : p+2 ≤ a) (hr : r+2 ≤ b)
    (P : Path M (face s p a d) l x) (Q : Path M (face s r b e) w y)
    (X : rel x = out f (a+d)) (Y : rel y = out f (b+e))
    (S : word 0 l = word 0 w) :
    ∃ n ≥ a+e, rel (join 0 x y) = out f n ∧
      ∃ T, Path M (face s p a e) T (join 0 x y) ∧ word 0 T = word 0 l := by
  obtain ⟨sy,T,R,W,_⟩ := seam P Q (by simp [synced,face,tr,input,absAt];omega) S
  rw [cutJoin s hl hr] at R
  have H := R.relative
  rw [getFace] at H
  have last := preserve sy (by rw [X];exact g.halt _) (by rw [Y];exact g.halt _)
  obtain ⟨n,le,E⟩ := finalShape g hp (by omega : 2 ≤ a+e-p) H last
  exact ⟨n,by omega,E,T,R,W⟩

theorem block (g : Rules M s f) (hp : 1 ≤ p) (hq : 1 ≤ r)
    (hl : p+2 ≤ a) (hr : r+2 ≤ b)
    (A : label M s f p a d u) (B : label M s f r b e u) :
    label M s f p a e u := by
  obtain ⟨l,x,P,X,U⟩ := A
  obtain ⟨w,y,Q,Y,V⟩ := B
  obtain ⟨n,le1,K,T,H,W⟩ := half g hp hl hr P Q X Y (U.trans V.symm)
  obtain ⟨m,le2,L,_⟩ := half g hq hr hl Q P Y X (V.trans U.symm)
  have := conserve X Y K L
  rw [show n=a+e by omega] at K
  exact ⟨T,_,H,K,W.trans U⟩

#print axioms unique
#print axioms block
end Channel

-- ===== Exterior =====
/-! The two cuts lie in the blank gap between the original interval
and the translated output. If their words agree, inserting the gap
would give two head locations for the same relative output. -/
namespace Exterior
open Sesame7Cuts Excursion DoubleCuts PairOrder Finset
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {σ : Type} {M : Machine σ} {s f : σ} {p q r u : ℕ}
         {h a b : ℤ} {l w : Log σ} {x y z : Point σ}

lemma sameLength (U : Path M x l y) (V : Path M x w z) (len : l.length = w.length) : y = z := by
  induction U generalizing w with
  | nil => cases V <;> simp_all
  | @more x m y l e _ ih =>
    cases V with
    | nil => simp at len
    | more e' v =>
      cases Channel.deterministic e e'
      exact ih v (Nat.succ.inj len)

lemma only (g : Rules M s f) (hr : 1 ≤ r) (hu : 2 ≤ u)
    (U : Path M x l (absAt (pair s r u) a)) (V : Path M x w (absAt (pair s r u) b)) : a=b := by
  have du : run M (rel x) l.length = some (pair s r u) := by simpa only [rel_abs] using U.relative
  have dv : run M (rel x) w.length = some (pair s r u) := by simpa only [rel_abs] using V.relative
  exact congrArg Point.h (sameLength U V (distinctTime g hr hu du dv))

lemma shiftAt (c : Config σ) (h d : ℤ) : tr d (absAt c h) = absAt c (h+d) := by
  simp only [tr,absAt]
  congr 1
  funext i
  rw [show i-d-h=i-(h+d) by omega]

lemma leftJoin (s : σ) (p q : ℕ) (h z d : ℤ) (lo : h+p+q+2 < z) (pos : 0 ≤ d) :
    join (z+d) (absAt (pair s p q) h) (tr d (absAt (pair s p q) h)) = absAt (pair s p q) h := by
  simp only [join,absAt,tr,show h < z+d by omega,↓reduceIte]
  congr 1
  funext i
  unfold joinT
  split
  · rfl
  simp only [pair,decide_eq_decide]
  omega

lemma rightJoin (s : σ) (p q : ℕ) (h z d : ℤ) (hi : z+d ≤ h) (pos : 0 ≤ d) :
    join (z+d) (absAt (pair s p q) h) (tr d (absAt (pair s p q) h)) =
      tr d (absAt (pair s p q) h) := by
  simp only [join,absAt,tr,show ¬h < z+d by omega,↓reduceIte]
  congr 1
  funext i
  unfold joinT
  split
  · simp only [pair,decide_eq_decide]
    omega
  rfl

theorem distinct (g : Rules M s f) (hr : 1 ≤ r) (hu : 2 ≤ u)
    (path : Path M (input s p q) l (absAt (pair s r u) h))
    (lt : a < b)
    (space : ((p:ℤ)+q+2 < a ∧ b ≤ h) ∨ (h+r+u+2 < a ∧ b ≤ 0)) :
    word a l ≠ word b l := by
  let d := b-a
  have pd : 0 < d := by unfold d;omega
  have ed : b = a+d := by unfold d;omega
  rw [ed] at space ⊢
  intro eq
  have agree : word (a+d) l = word (a+d) (shift d l) := by rw [shift_word,eq]
  have sy : synced (a+d) (input s p q) (tr d (input s p q)) := by
    simp only [synced,input,absAt,tr]
    omega
  obtain ⟨_,L,H,_⟩ := splice (a:=a) (by omega) path (path.translate d) sy agree
  unfold input at H path
  rcases space with ⟨lo,hi⟩ | ⟨lo,hi⟩
  · rw [leftJoin s p q 0 a d (by omega) pd.le,rightJoin s r u h a d hi pd.le,shiftAt] at H
    have := only g hr hu path H
    omega
  rw [rightJoin s p q 0 a d hi pd.le,leftJoin s r u h a d lo pd.le] at H
  have P := path.translate d
  rw [shiftAt (pair s r u)] at P
  have := only g hr hu H P
  omega
end Exterior

-- ===== OuterBill =====
namespace Exterior
open Sesame7Cuts Excursion DoubleCuts Finset
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {k p q r u : ℕ} {M : Machine (Fin k)} {s f : Fin k}
         {h a b : ℤ} {l : Log (Fin k)}

lemma sumWords (S : Finset ℤ) (l : Log (Fin k)) :
    (∑ i ∈ S, (word i l).length) ≤ l.length := by
  induction l with
  | nil => simp [word]
  | cons e l ih =>
    have hd : (S.filter fun i => e.1=i).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro i hi j hj
      exact (mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2
    have plus (i : ℤ) : (word i (e::l)).length =
        (word i l).length + (if e.1=i then 1 else 0) := by
      rw [word_cons];split <;>simp
    simp only [plus,sum_add_distrib,List.length_cons]
    exact Nat.add_le_add ih (by rw [sum_boole];exact hd)

def budget (k m : ℕ) := m * ∑ i ∈ range m, k^i

lemma toll (S : Finset ℤ) (l : Log (Fin k)) (m : ℕ)
    (apart : ∀ i ∈ S, ∀ j ∈ S, i < j → word i l ≠ word j l) :
    m*S.card ≤ l.length + budget k m := by
  let T := S.filter fun i => (word i l).length < m
  have few : T.card ≤ (words k m).card := by
    apply Finset.card_le_card_of_injOn (fun i => word i l)
    · intro i hi
      exact words_mem _ (mem_filter.mp hi).2
    · intro i hi j hj eq
      rcases lt_trichotomy i j with lt|e|lt
      · exact (apart i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 lt eq).elim
      · exact e
      exact (apart j (mem_filter.mp hj).1 i (mem_filter.mp hi).1 lt eq.symm).elim
  have charge : m*(S \ T).card ≤ l.length := by
    rw [Nat.mul_comm,← smul_eq_mul,← sum_const]
    refine le_trans ?_ (sumWords (S \ T) l)
    apply sum_le_sum
    intro i hi
    obtain ⟨ins,nt⟩ := mem_sdiff.mp hi
    exact Nat.le_of_not_gt (fun L => nt (mem_filter.mpr ⟨ins,L⟩))
  have sub : T ⊆ S := filter_subset _ _
  have eq := card_sdiff_add_card_eq_card sub
  rw [← eq,Nat.mul_add]
  exact Nat.add_le_add charge (Nat.mul_le_mul_left _ (few.trans (words_card _ _)))

theorem bound (g : Rules M s f) (hr : 1 ≤ r) (hu : 2 ≤ u)
    (path : Path M (input s p q) l (absAt (pair s r u) h)) (m : ℕ) :
    m*h.natAbs ≤ l.length + budget k m + m*(max (p+q) (r+u)+2) := by
  let L := max (p+q) (r+u)+2
  suffices ∃ S : Finset ℤ, h.natAbs ≤ S.card+L ∧
      ∀ i ∈ S, ∀ j ∈ S, i < j → word i l ≠ word j l by
    obtain ⟨S,sz,diff⟩ := this
    have a := Nat.mul_le_mul_left m sz
    rw [Nat.mul_add] at a
    exact a.trans (Nat.add_le_add_right (toll S l m diff) (m*L))
  by_cases pos : 0 ≤ h
  · refine ⟨Icc ((p:ℤ)+q+3) h,?_,?_⟩
    · rw [Int.card_Icc];unfold L;omega
    intro i hi j hj lt
    exact distinct g hr hu path lt (.inl (by rw [mem_Icc] at hi hj;omega))
  refine ⟨Icc (h+r+u+3) 0,?_,?_⟩
  · rw [Int.card_Icc];unfold L;omega
  intro i hi j hj lt
  exact distinct g hr hu path lt (.inr (by rw [mem_Icc] at hi hj;omega))
#print axioms bound
end Exterior

-- ===== NoFlight =====
namespace Exterior
open Sesame7Cuts Excursion DoubleCuts Finset Directional
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {k : ℕ} {M : Machine (Fin k)} {s f : Fin k}

/-- Neither head translation nor the input size can pay for all the work.
Uniform in running time, with no assumption about the chosen return. -/
theorem slow (g : Rules M s f) (u v : ℕ) :
    ∃ q : ℕ, q.Prime ∧ ∃ (h : ℤ) (l : Log (Fin k)),
      Raise M s 2 q h l ∧ u*h.natAbs+v < l.length := by
  let D := 2*u+1
  let B := surcharge (capacity M) (rightStates M).card 0 D
  obtain ⟨q,hi,hp⟩ := Nat.exists_infinite_primes (B+budget k (2*u)+12*u+2*v+1)
  obtain ⟨t,_,run1⟩ := (g.update 2 q le_rfl hp.two_le).1 ⟨Nat.prime_two,hp⟩
  obtain ⟨l,y,path,_,fin⟩ := extract (x:=input s 2 q)
    (by simpa only [input,rel_abs] using run1)
  have ar : Raise M s 2 q y.h l := by
    unfold Raise
    rw [←fin,abs_rel]
    exact path
  refine ⟨q,hp,y.h,l,ar,?_⟩
  have A := chargeAll g le_rfl hp.two_le ar le_rfl le_rfl 0 D
  have R := bound g (show 1 ≤ 2+q by omega) le_rfl ar (2*u)
  change (2+1)*0 + (q+1)*D ≤ l.length+B at A
  change 2*u*y.h.natAbs ≤ l.length+budget k (2*u)+2*u*(max (2+q) (2+q+2)+2) at R
  rw [max_eq_right (by omega : 2+q ≤ 2+q+2)] at R
  unfold D at A
  rw [show (q+1)*(2*u+1) = 2*u*q+2*u+q+1 by ring] at A
  rw [show 2*u*(2+q+2+2) = 2*u*q+12*u by ring,
      show 2*u*y.h.natAbs=2*(u*y.h.natAbs) by ring] at R
  omega

theorem noSpeed (g : Rules M s f) (a b c : ℤ)
    (frame : ∀ (q : ℕ), q.Prime → ∀ h l, Raise M s 2 q h l →
      a*h = b*2 + c*(l.length:ℤ)) : c=0 := by
  by_contra cn
  obtain ⟨q,hq,h,l,P,large⟩ := slow g a.natAbs (b*2).natAbs
  have eq : c*(l.length:ℤ) = a*h-(b*2) := by linarith only [frame q hq h l P]
  have B := Int.natAbs_sub_le (a*h) (b*2)
  rw [←eq,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast] at B
  have pos : 1 ≤ c.natAbs := by omega
  have e := Nat.mul_le_mul_right l.length pos
  omega
#print axioms slow
#print axioms noSpeed
end Exterior

-- ===== LedgerGraph =====
/-! Real transitions are charged by what they do: destination, motion and
net change in the number of ones. Only include edges actually used
between two pair configurations with p,q ≥ 2 at the start. -/
namespace Productive
open Sesame7Cuts Excursion
set_option autoImplicit false
set_option maxHeartbeats 3400000
variable {σ : Type} {M : Machine σ} {s z : σ}
         {x y v : Point σ} {l w : Log σ}

structure Edge (σ : Type) where
  src : σ
  dst : σ
  move : ℤ
  ink : ℤ

def bit (b : Bool) : ℤ := if b then 1 else 0
def edge (x y : Point σ) : Edge σ :=
  ⟨x.q,y.q,y.h-x.h,bit (y.t x.h)-bit (x.t x.h)⟩

def action (M : Machine σ) (q : σ) (b : Bool) : Edge σ :=
  match (if b then (M q).2 else (M q).1) with
  | none => ⟨q,q,0,0⟩
  | some (w,d,j) => ⟨q,j,if d then 1 else -1,bit w - bit b⟩

lemma read (e : Jump M x y) : edge x y = action M x.q (x.t x.h) := by
  obtain ⟨w,d,a,b,c⟩ := e
  unfold cell at a
  simp only [edge,action,a,b,c,ite_true,add_sub_cancel_left]

def Before (M : Machine σ) (s : σ) (x : Point σ) : Prop :=
  ∃ p q, 2 ≤ p ∧ 2 ≤ q ∧ ∃ l, Path M (input s p q) l x
def After (M : Machine σ) (s : σ) (x : Point σ) : Prop :=
  ∃ p q, 1 ≤ p ∧ 2 ≤ q ∧ ∃ h l, Path M x l (absAt (pair s p q) h)
def Used (M : Machine σ) (s : σ) (e : Edge σ) : Prop :=
  ∃ x y, Before M s x ∧ Jump M x y ∧ After M s y ∧ edge x y=e
def Fork (M : Machine σ) (s v : σ) : Prop :=
  ∃ e f, Used M s e ∧ Used M s f ∧ e.src=v ∧ f.src=v ∧ e≠f
def Mono (M : Machine σ) (s z : σ) : Prop :=
  ∀ e f, Used M s e → Used M s f → e.src ≠ z → e.src=f.src → e=f

lemma two (u : Used M s (action M z false)) (v : Used M s (action M z true))
    (d : action M z false ≠ action M z true) : Fork M s z := by
  have r (b) : (action M z b).src=z := by unfold action;split <;>rfl
  exact ⟨_,_,u,v,r _,r _,d⟩

lemma reads (fork : Fork M s z) :
    Used M s (action M z false) ∧ Used M s (action M z true) ∧ action M z false ≠ action M z true := by
  have ok {e : Edge σ} (U : Used M s e) (d : e.src=z) :
      e=action M z false ∨ e=action M z true := by
    obtain ⟨x,y,_,j,_,rfl⟩ := U
    rw [read j,show x.q=z from d]
    cases x.t x.h <;> simp
  obtain ⟨e,f,U,V,a,b,d⟩ := fork
  rcases ok U a with h|h <;> rcases ok V b with k|k <;> grind

lemma pathAppend (a : Path M x l y) (b : Path M y w v) : Path M x (l++w) v := by
  induction a with
  | nil => exact b
  | more e _ ih => exact .more e (ih b)

lemma moreB (p : Before M s x) (t : Path M x l y) : Before M s y := by
  obtain ⟨p,q,h,u,L,c⟩ := p
  exact ⟨p,q,h,u,_,pathAppend c t⟩
lemma moreA (t : Path M x l y) (p : After M s y) : After M s x := by
  obtain ⟨p,q,h,u,a,L,c⟩ := p
  exact ⟨p,q,h,u,a,_,pathAppend t c⟩

lemma start (s : σ) {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    Before M s (input s p q) := ⟨p,q,hp,hq,_,.nil _⟩
lemma endAt (s : σ) {p q : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q) (h : ℤ) :
    After M s (absAt (pair s p q) h) := ⟨p,q,hp,hq,h,_,.nil _⟩

lemma back {Q : σ → Prop} (step : ∀ e, Used M s e → Q e.dst → Q e.src)
    (a : Before M s x) (p : Path M x l y) (b : After M s y) (last : Q y.q) : Q x.q := by
  induction p with
  | nil => exact last
  | @more x m y l j rest ih =>
    exact step _ ⟨x,m,a,j,moreA rest b,rfl⟩ (ih (moreB a (.more j (.nil _))) b last)

/-- Stop at the first visit to z. Beyond that vertex the choice can depend
on a read bit. Elsewhere there is a unique effect on every used edge. -/
inductive Road (M : Machine σ) (s z : σ) : σ → List (Edge σ) → Prop where
| zero : Road M s z z []
| cons {e L} : Used M s e → e.src ≠ z → Road M s z e.dst L →
    Road M s z e.src (e::L)

lemma oneRoad (mono : Mono M s z) {q : σ} {L R : List (Edge σ)}
    (p : Road M s z q L) (r : Road M s z q R) : L=R := by
  induction p generalizing R with
  | zero =>
    generalize h : z = u at r
    cases r with
    | zero => rfl
    | cons _ ne _ => exact (ne rfl).elim
  | @cons e L a n _ ih =>
    generalize h : e.src = u at r
    cases r with
    | zero => exact (n h).elim
    | @cons f W b _ c =>
      have eq := mono _ _ a b n h
      subst f
      rw [ih c]

lemma reachStep (e : Edge σ) (u : Used M s e) (r : ∃ L, Road M s z e.dst L) :
    ∃ L, Road M s z e.src L := by
  by_cases h : e.src=z
  · rw [h];exact ⟨_,.zero⟩
  obtain ⟨L,p⟩ := r
  exact ⟨_,.cons u h p⟩

lemma home (hz : z=s ∨ Fork M s z) : ∃ L, Road M s z s L := by
  rcases hz with h | ⟨e,_,⟨x,y,A,j,B,rfl⟩,_,h,_,_⟩
  · subst z; exact ⟨_,.zero⟩
  obtain ⟨p,q,hp,hq,l,path⟩ := A
  have fin : ∃ L, Road M s z x.q L := by
    rw [show x.q=z from h];exact ⟨_,.zero⟩
  exact back (Q:=fun q => ∃ L, Road M s z q L) reachStep (start _ hp hq)
    path (moreA (.more j (.nil _)) B) fin

lemma access (hz : z=s ∨ Fork M s z) {e : Edge σ} (u : Used M s e) :
    ∃ L, Road M s z e.dst L := by
  obtain ⟨x,y,A,J,⟨p,q,hp,hq,h,l,path⟩,rfl⟩ := u
  exact back (Q:=fun q => ∃ L, Road M s z q L) reachStep
    (moreB A (.more J (.nil _))) path (endAt s hp hq h) (home hz)

end Productive

-- ===== FlowCore =====
-- VertexFlow
namespace Productive
open Classical
open Sesame7Cuts Excursion
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {σ : Type} {M : Machine σ} {s z : σ}

def Cob (M : Machine σ) (s : σ) (C : Edge σ → ℤ) : Prop :=
  ∃ P : σ → ℤ, ∀ e, Used M s e → C e = P e.src - P e.dst

lemma choice {e : Edge σ} (U : Used M s e) : ∃ b, e=action M e.src b := by
  obtain ⟨x,y,_,j,_,rfl⟩ := U
  exact ⟨_,read j⟩
noncomputable def select {e : Edge σ} (U : Used M s e) : Bool := (choice U).choose
lemma selected {e : Edge σ} (U : Used M s e) : e=action M e.src (select U) :=
  (choice U).choose_spec

/-- A table with one productive branch has at most two degrees of
freedom in additive charges, after telescoping the state contribution. -/
lemma quotient (mono : Mono M s z) (hz : z=s ∨ Fork M s z) (C : Edge σ → ℤ) :
    ∃ (P : σ → ℤ) (u : Bool → ℤ), ∀ e, ∀ U : Used M s e,
      C e = P e.src - P e.dst + if e.src=z then u (select U) else 0 := by
  classical
  let R (q : σ) := if h : ∃ L, Road M s z q L then h.choose else []
  have exactR {q L} (p : Road M s z q L) : R q = L := by
    dsimp [R]
    split
    · rename_i h;exact oneRoad mono h.choose_spec p
    exact (by rename_i h;exact (h ⟨L,p⟩).elim)
  let P (q : σ) := ((R q).map C).sum
  let u (b : Bool) := C (action M z b) + P (action M z b).dst - P z
  refine ⟨P,u,?_⟩
  intro e U
  split
  · rename_i h
    have a := selected U
    rw [h]
    unfold u
    rw [h] at a
    rw [←a]
    ring
  rename_i h
  obtain ⟨L,T⟩ := access hz U
  dsimp only [P]
  rw [exactR T,exactR (.cons U h T),List.map_cons,List.sum_cons]
  ring

def Time {σ : Type} (_ : Edge σ) : ℤ := 1
def Ink {σ : Type} (e : Edge σ) := e.ink
def Move {σ : Type} (e : Edge σ) := e.move

def Independent (M : Machine σ) (s : σ) : Prop :=
  ∀ a b : ℤ, Cob M s (fun e => a*Ink e+b) → a=0 ∧ b=0

theorem dependent (mono : Mono M s z) (hz : z=s ∨ Fork M s z)
    (ind : Independent M s) (C : Edge σ → ℤ) :
    ∃ a b c : ℤ, a≠0 ∧ Cob M s (fun e => a*C e-b*Ink e-c) := by
  obtain ⟨P,m,R⟩ := quotient mono hz Ink
  obtain ⟨Q,t,S⟩ := quotient mono hz Time
  obtain ⟨H,d,T⟩ := quotient mono hz C
  have cancel (a b : ℤ) (h : ∀ u, a*m u + b*t u = 0) : a=0 ∧ b=0 := by
    apply ind
    refine ⟨fun q => a*P q+b*Q q,?_⟩
    intro e E
    have X := R e E
    have Y := S e E
    unfold Time at Y
    by_cases w : e.src=z
    · rw [ite_eq_left w] at X Y
      linear_combination a*X+b*Y+h (select E)
    rw [ite_eq_right w] at X Y
    linear_combination a*X+b*Y
  let A := m false*t true - m true*t false
  have nz : A ≠ 0 := by
    intro ah
    unfold A at ah
    obtain ⟨a,b⟩ := cancel (t true) (-m true) (by
      intro u;cases u
      · linear_combination ah
      · ring)
    obtain ⟨c,d⟩ := cancel (t false) (-m false) (by
      intro u;cases u
      · ring
      · linear_combination -ah)
    have f := (cancel 0 1 (by intro u;cases u <;>simp [a,c])).2
    exact one_ne_zero f
  let B := d false*t true - d true*t false
  let D := m false*d true - m true*d false
  have cr (i : Bool) : A*d i-B*m i-D*t i=0 := by
    unfold A B D;cases i <;>ring
  refine ⟨A,B,D,nz,fun q => A*H q-B*P q-D*Q q,?_⟩
  intro e E
  have X := R e E
  have Y := S e E
  have Z := T e E
  unfold Time at Y
  by_cases w : e.src=z
  · rw [ite_eq_left w] at X Y Z
    linear_combination A*Z-B*X-D*Y+cr (select E)
  rw [ite_eq_right w] at X Y Z
  linear_combination A*Z-B*X-D*Y
#print axioms dependent
end Productive

-- PairMass
namespace Productive
open Sesame7Cuts Excursion Finset
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {σ : Type} {M : Machine σ} {s : σ}
         {x y v : Point σ} {l w : Log σ}

def mass (A : Finset ℤ) (x : Point σ) := ∑ i ∈ A, bit (x.t i)
def mom (A : Finset ℤ) (x : Point σ) := ∑ i ∈ A, i * bit (x.t i)

lemma total {A : Finset ℤ} {p q : ℕ} {h : ℤ}
    (visit : Icc h (h+p+q+2) ⊆ A) : mass A (absAt (pair s p q) h) = p+q+2 := by
  have fil : A.filter (fun i => (absAt (pair s p q) h).t i = true) =
      (Icc h (h+p+q+2)).erase (h+p+1) := by
    ext j
    have h1 : (absAt (pair s p q) h).t j = true ↔
        j ∈ (Icc h (h+p+q+2)).erase (h+p+1) := by
      simp only [mem_erase,mem_Icc,absAt,pair,decide_eq_true_eq]
      omega
    rw [mem_filter,h1]
    exact and_iff_right_of_imp (fun h => visit (mem_erase.mp h).2)
  unfold mass bit
  rw [sum_boole,fil,card_erase_of_mem (by rw [mem_Icc];omega),Int.card_Icc]
  omega

lemma jumpMass {A : Finset ℤ} (j : Jump M x y) (u : x.h ∈ A) :
    mass A y-mass A x=(edge x y).ink ∧
    mom A y-mom A x=x.h*(edge x y).ink := by
  unfold mass mom
  rw [←sum_sub_distrib,←sum_sub_distrib]
  constructor
  · rw [sum_eq_single_of_mem x.h u]
    · rfl
    intro i _ h
    rw [j.same h,sub_self]
  rw [sum_eq_single_of_mem x.h u,←mul_sub]
  · rfl
  intro i _ h
  rw [j.same h,sub_self]

lemma downMom (s : σ) (p q : ℕ) (hp : 2 ≤ p)
    {A : Finset ℤ} (visit : Icc (0:ℤ) (0+p+q+2) ⊆ A) :
    mom A (absAt (pair s (p-1) (q+1)) 0) - mom A (input s p q) = 1 := by
  have j : (p:ℤ) ∈ A := visit (mem_Icc.mpr (by omega))
  have j' : (p:ℤ)+1 ∈ A := visit (mem_Icc.mpr (by omega))
  let x := input s p q
  let y := absAt (pair s (p-1) (q+1)) 0
  have same (i : ℤ) : i * bit (y.t i) - i * bit (x.t i) =
      (if i=(p:ℤ) then -(p:ℤ) else 0) + (if i=(p:ℤ)+1 then (p:ℤ)+1 else 0) := by
    by_cases e : i=(p:ℤ)
    · subst i
      simp only [x,y,input,absAt,pair,bit,decide_eq_true_eq]
      split_ifs <;> simp <;>omega
    by_cases f : i=(p:ℤ)+1
    · subst i
      simp only [x,y,input,absAt,pair,bit,decide_eq_true_eq]
      split_ifs <;> simp at *;omega
    have b : y.t i=x.t i := by
      simp only [x,y,input,absAt,pair,decide_eq_decide]
      omega
    rw [b,ite_eq_right e,ite_eq_right f,sub_self,add_zero]
  change mom A y - mom A x = 1
  unfold mom
  rw [←sum_sub_distrib]
  simp only [same,sum_add_distrib]
  simp [j,j']

/-- Integrate a local affine identity along a genuine return. The finite
observation set is enlarged to include all cells touched by the run. -/
lemma integrate (V : σ → ℤ) (c : ℤ) (F : Finset ℤ → Point σ → ℤ)
    (loc : ∀ x y, Jump M x y → Used M s (edge x y) → ∀ A, x.h ∈ A →
      F A y - F A x = c + V x.q - V y.q)
    (a : Before M s x) (p : Path M x l y) (b : After M s y) (S : Finset ℤ) :
    ∃ A : Finset ℤ, S ⊆ A ∧ F A y - F A x = c*l.length + V x.q - V y.q := by
  suffices ∃ R : Finset ℤ, ∀ A : Finset ℤ, R ⊆ A →
      F A y - F A x = c*l.length + V x.q - V y.q by
    obtain ⟨R,h⟩ := this
    exact ⟨S ∪ R,subset_union_left,h _ subset_union_right⟩
  induction p with
  | nil => exact ⟨∅,fun A _ => by simp⟩
  | @more x m y l j p ih =>
    obtain ⟨R,h⟩ := ih (moreB a (.more j (.nil _))) b
    refine ⟨insert x.h R,?_⟩
    intro A u
    have L := loc x m j ⟨x,m,a,j,moreA p b,rfl⟩ A (u (mem_insert_self _ _))
    have K := h A (fun i hi => u (mem_insert_of_mem hi))
    rw [List.length_cons,Nat.cast_add,Nat.cast_one]
    linear_combination L+K
end Productive

-- FlowReturn
namespace Productive
open Sesame7Cuts Excursion DoubleCuts Finset
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {σ : Type} {M : Machine σ} {s f : σ} {a b c : ℤ}
         {p q r u : ℕ} {h : ℤ} {l : Log σ}

lemma sums (co : Cob M s (fun e => a*Move e-b*Ink e-c))
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 1 ≤ r) (hu : 2 ≤ u)
    (path : Path M (input s p q) l (absAt (pair s r u) h)) :
    a*h = b*((r:ℤ)+u-p-q) + c*(l.length:ℤ) := by
  obtain ⟨V,law⟩ := co
  let F (A : Finset ℤ) (x : Point σ) := a*x.h-b*mass A x
  have localStep (x y : Point σ) (j : Jump M x y) (U : Used M s (edge x y))
      (A : Finset ℤ) (ins : x.h ∈ A) : F A y - F A x = c + V x.q - V y.q := by
    have m := (jumpMass j ins).1
    have t := law _ U
    change a*(y.h-x.h)-b*(edge x y).ink-c=V x.q-V y.q at t
    unfold F
    rw [←m] at t
    linarith only [t]
  obtain ⟨A,S,E⟩ := integrate V c F localStep (start s hp hq) path (endAt s hr hu h)
    (Icc (0:ℤ) (0+p+q+2) ∪ Icc h (h+r+u+2))
  unfold F input at E
  rw [total (subset_union_right.trans S),total (subset_union_left.trans S)] at E
  change a*h-b*((r:ℤ)+u+2)-(a*0-b*((p:ℤ)+q+2)) = _ + V s - V s at E
  linarith only [E]

lemma retreat (g : Rules M s f) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (bad : ¬(p.Prime ∧ q.Prime)) : ∃ h l, Decr M s p q h l := by
  obtain ⟨t,_,r⟩ := (g.update _ _ hp hq).2 bad
  obtain ⟨L,y,P,_,fin⟩ := extract (x:=input s p q) (by simpa only [input,rel_abs] using r)
  refine ⟨y.h,L,?_⟩
  unfold Decr decEnd
  rw [←fin,abs_rel]
  exact P

lemma advance (g : Rules M s f) (hq : q.Prime) : ∃ h l, Path M (input s 2 q) l (absAt (pair s (2+q) 2) h) := by
  obtain ⟨t,_,r⟩ := (g.update _ _ le_rfl hq.two_le).1 ⟨Nat.prime_two,hq⟩
  obtain ⟨L,y,P,_,fin⟩ := extract (x:=input s 2 q) (by simpa only [input,rel_abs] using r)
  refine ⟨y.h,L,?_⟩
  rw [←fin,abs_rel]
  exact P

lemma downCharge (co : Cob M s (fun e => a*Move e-b*Ink e-c))
    (hp : 2 ≤ p) (hq : 2 ≤ q) (P : Decr M s p q h l) :
    a*h=c*(l.length:ℤ) := by
  have t := sums co hp hq (show 1 ≤ p-1 by omega) (show 2 ≤ q+1 by omega) P
  rwa [show ((↑(p-1):ℤ)+↑(q+1)-p-q)=0 by omega,mul_zero,zero_add] at t

lemma upCharge (co : Cob M s (fun e => a*Move e-b*Ink e-c))
    (hq : q.Prime) (P : Path M (input s 2 q) l (absAt (pair s (2+q) 2) h)) :
    a*h=b*2+c*(l.length:ℤ) := by
  have t := sums co le_rfl hq.two_le (show 1 ≤ 2+q by omega) le_rfl P
  rwa [show (↑(2+q):ℤ)+↑(2:ℕ)-↑(2:ℕ)-q=2 by omega] at t

theorem independent (g : Rules M s f) : Independent M s := by
  intro a b H
  have co : Cob M s (fun e => 0*Move e - (-a)*Ink e-(-b)) := by
    simpa only [zero_mul,neg_mul,zero_sub,neg_neg,zero_add,sub_neg_eq_add] using H
  obtain ⟨h,l,P⟩ := retreat g (show 2 ≤ 4 by decide) le_rfl (by decide)
  have z := downCharge co (by decide : 2 ≤ 4) le_rfl P
  have pos : (0:ℤ)< l.length := by have := decCost (by decide : 2 ≤ 4) le_rfl P;omega
  rw [zero_mul,eq_comm] at z
  have eb : b=0 := neg_eq_zero.mp ((mul_eq_zero.mp z).resolve_right pos.ne')
  obtain ⟨h',L,Q⟩ := advance g Nat.prime_two
  have w := upCharge co Nat.prime_two Q
  rw [eb] at w
  exact ⟨by linarith only [w],eb⟩

lemma rest {k : ℕ} {T : Machine (Fin k)} {e z : Fin k} (g : Rules T e z)
    (co : Cob T e (fun f => a*Move f-b*Ink f-c)) : c=0 :=
  Exterior.noSpeed g a b c (fun _ hq _ _ p => upCharge co hq p)
#print axioms independent
#print axioms rest
end Productive

-- FlowMoment
namespace Productive
open Sesame7Cuts Excursion
set_option autoImplicit false
set_option maxHeartbeats 4000000
variable {σ : Type} {M : Machine σ} {s f : σ} {a b : ℤ}
         {p q : ℕ} {h : ℤ} {l : Log σ}

/-- If motion reduces to an ink charge modulo a vertex difference, the
first spatial moment has an additive representative on the same edges.
The quadratic correction removes the term from changing the total mass. -/
def driftCost (b : ℤ) (V : σ → ℤ) (e : Edge σ) :=
  -b * (Ink e)^2 - 2 * V e.src * Ink e

def locked (a b : ℤ) (V : σ → ℤ) (A : Finset ℤ) (x : Point σ) :=
  a*x.h - b*mass A x + V x.q
def adjust (a b : ℤ) (V : σ → ℤ) (A : Finset ℤ) (x : Point σ) :=
  2*a*mom A x - b*(mass A x)^2 - 2*mass A x*locked a b V A x

def Glue (M : Machine σ) (s : σ) (a b : ℤ) (V : σ → ℤ) : Prop :=
  ∀ e, Used M s e → a*Move e-b*Ink e=V e.src-V e.dst

lemma correct {V : σ → ℤ} (law : Glue M s a b V)
    {x y : Point σ} (j : Jump M x y) (U : Used M s (edge x y))
    {A : Finset ℤ} (touch : x.h ∈ A) :
    adjust a b V A y - adjust a b V A x = driftCost b V (edge x y) := by
  obtain ⟨d,F⟩ := jumpMass j touch
  have same : locked a b V A y = locked a b V A x := by
    have t := law _ U
    change a*(y.h-x.h)-b*(edge x y).ink=V x.q-V y.q at t
    rw [←d] at t
    unfold locked
    linear_combination t
  unfold adjust
  rw [same,sub_eq_iff_eq_add.mp d,sub_eq_iff_eq_add.mp F]
  unfold locked driftCost Ink
  change _ = -b * (edge x y).ink ^ 2 - 2 * V x.q * (edge x y).ink
  ring

lemma oneHole {V : σ → ℤ} (law : Glue M s a b V) (ne : a≠0)
    {d u v : ℤ} (cost : Cob M s (fun e => d*driftCost b V e-u*Ink e-v))
    (hp : 2 ≤ p) (hq : 2 ≤ q) (P : Decr M s p q h l) :
    d*(2*a)=v*(l.length:ℤ) := by
  have co : Cob M s (fun e => a*Move e-b*Ink e-0) := by
    refine ⟨V,?_⟩;simpa only [Glue,sub_zero] using law
  have zero := downCharge co hp hq P
  rw [zero_mul] at zero
  have Z := (mul_eq_zero.mp zero).resolve_left ne
  subst h
  obtain ⟨W,spec⟩ := cost
  let F (A : Finset ℤ) (x : Point σ) := d*adjust a b V A x-u*mass A x
  have localStep (x y : Point σ) (j : Jump M x y) (U : Used M s (edge x y))
      (A : Finset ℤ) (ins : x.h ∈ A) : F A y - F A x = v + W x.q - W y.q := by
    have m := (jumpMass j ins).1
    have val := correct law j U ins
    have t := spec _ U
    change d*driftCost b V (edge x y)-u*(edge x y).ink-v=W x.q-W y.q at t
    unfold F
    linear_combination t + d*val - u*m
  have path : Path M (input s p q) l (absAt (pair s (p-1) (q+1)) 0) := P
  obtain ⟨A,S,E⟩ := integrate W v F localStep (start s hp hq) path
    (endAt s (by omega : 1 ≤ p-1) (by omega : 2 ≤ q+1) 0) (Finset.Icc (0:ℤ) (0+p+q+2))
  have masses : mass A (absAt (pair s (p-1) (q+1)) 0) = mass A (input s p q) := by
    have S' : Finset.Icc (0:ℤ) (0+↑(p-1)+↑(q+1)+2) ⊆ A := by
      rwa [show (0:ℤ)+↑(p-1)+↑(q+1)+2=0+p+q+2 by omega]
    unfold input
    rw [total S',total S]
    omega
  have eq := downMom s p q hp S
  unfold F adjust locked at E
  rw [masses,sub_eq_iff_eq_add.mp eq] at E
  simp only [input,absAt,pair,mul_zero] at E
  linarith only [E]

lemma growing (g : Rules M s f) (N : ℕ) :
    ∃ p ≥ 2, ∃ h l, Decr M s p 2 h l ∧ N < l.length := by
  let p := 2*(N+2)
  have B : ¬ p.Prime := Nat.not_prime_of_dvd_of_lt (by unfold p; exact dvd_mul_right _ _)
    (by decide : 2 ≤ 2) (by unfold p;omega)
  have up : 2 ≤ p := by unfold p;omega
  obtain ⟨h,l,H⟩ := retreat g up le_rfl (fun a => B a.1)
  have bound := decCost up le_rfl H
  exact ⟨p,up,h,l,H,by unfold p at bound;omega⟩

lemma third {V : σ → ℤ} (g : Rules M s f) (law : Glue M s a b V) (ne : a≠0)
    {d u v : ℤ} (cost : Cob M s (fun e => d*driftCost b V e-u*Ink e-v)) : d=0 := by
  obtain ⟨p,hp,h,l,P,big⟩ := growing g (d*(2*a)).natAbs
  have A := oneHole law ne cost hp le_rfl P
  have vv : v=0 := by
    by_contra e
    rw [A,Int.natAbs_mul,Int.natAbs_natCast] at big
    have := Nat.mul_le_mul_right l.length (show 1 ≤ v.natAbs by omega)
    omega
  rw [vv,zero_mul] at A
  exact (mul_eq_zero.mp A).resolve_right (mul_ne_zero (by decide) ne)

theorem rankThree {k : ℕ} {T : Machine (Fin k)} {e z : Fin k} (g : Rules T e z) :
    ∃ C : Edge (Fin k) → ℤ, ∀ a b c : ℤ,
      Cob T e (fun f => a*C f-b*Ink f-c) → a=0 ∧ b=0 ∧ c=0 := by
  suffices ∃ C : Edge (Fin k) → ℤ, ∀ a b c : ℤ, Cob T e (fun f => a*C f-b*Ink f-c) → a=0 by
    obtain ⟨C,H⟩ := this
    refine ⟨C,?_⟩
    intro a b c R
    have n := H a b c R
    subst a
    have Q : Cob T e (fun f => (-b)*Ink f+(-c)) := by
      simpa only [zero_mul,zero_sub,neg_mul,sub_eq_add_neg,zero_add] using R
    obtain ⟨s,t⟩ := independent g _ _ Q
    exact ⟨rfl,neg_eq_zero.mp s,neg_eq_zero.mp t⟩
  by_cases free : ∀ a b c : ℤ, Cob T e (fun f => a*Move f-b*Ink f-c) → a=0
  · exact ⟨Move,free⟩
  push Not at free
  obtain ⟨a,b,c,co,n⟩ := free
  have rc := rest g co
  subst c
  obtain ⟨V,H⟩ := co
  have lock : Glue T e a b V := by simpa only [Glue,sub_zero] using H
  exact ⟨driftCost b V,fun _ _ _ t => third g lock n t⟩

theorem twoForks {k : ℕ} {T : Machine (Fin k)} {e z : Fin k} (g : Rules T e z) :
    ∃ i j : Fin k, i≠j ∧ Fork T e i ∧ Fork T e j := by
  obtain ⟨C,H⟩ := rankThree g
  by_contra no
  obtain ⟨i,hit,mono⟩ : ∃ i, (i=e ∨ Fork T e i) ∧ Mono T e i := by
    by_cases some : ∃ j, Fork T e j
    · obtain ⟨j,F⟩ := some
      refine ⟨j,.inr F,?_⟩
      intro u v U V ne same
      by_contra bad
      exact no ⟨u.src,j,ne,⟨u,v,U,V,rfl,same.symm,bad⟩,F⟩
    refine ⟨e,.inl rfl,?_⟩
    intro u v U V _ same
    by_contra bad
    exact some ⟨u.src,u,v,U,V,rfl,same.symm,bad⟩
  obtain ⟨a,b,c,ne,co⟩ := dependent mono hit (independent g) C
  exact ne (H a b c co).1
#print axioms rankThree
#print axioms twoForks
end Productive

-- ===== TwinMass =====
namespace Productive
open Sesame7Cuts Excursion DoubleCuts Finset
set_option autoImplicit false
set_option maxHeartbeats 3600000
variable {σ : Type} {M : Machine σ} {s f : σ} {a b c : ℤ}
         {p q r u : ℕ} {h : ℤ} {l : Log σ}

lemma fullMoment {A : Finset ℤ} (s : σ)
    (visit : Icc h (h+p+q+2) ⊆ A) :
    2*mom A (absAt (pair s p q) h) =
    ((p:ℤ)+q+3)*(2*h+p+q+2) - 2*(h+p+1) := by
  let D := Icc h (h+p+q+2)
  let hole := h+p+1
  let z := 2*h+p+q+2
  have fil : A.filter (fun i => (absAt (pair s p q) h).t i = true) = D.erase hole := by
    ext j
    have h1 : (absAt (pair s p q) h).t j = true ↔ j ∈ D.erase hole := by
      simp only [D,hole,mem_erase,mem_Icc,absAt,pair,decide_eq_true_eq]
      omega
    rw [mem_filter,h1]
    exact and_iff_right_of_imp (fun g => visit (mem_erase.mp g).2)
  have reflect : (∑ i ∈ D, i) = ∑ i ∈ D, (z-i) := by
    refine sum_bij' (fun i _ => z-i) (fun i _ => z-i) ?_ ?_ ?_ ?_ ?_
    all_goals
      intro i hi
      simp only [D,z,mem_Icc] at *
      omega
  have full : 2*(∑ i ∈ D, i) = ((p:ℤ)+q+3)*z := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at reflect
    have card : (D.card:ℤ)=p+q+3 := by unfold D;rw [Int.card_Icc];omega
    rw [card] at reflect
    linarith only [reflect]
  have m : mom A (absAt (pair s p q) h) = ∑ i ∈ D.erase hole, i := by
    rw [← fil,sum_filter]
    simp [mom,bit]
  have mem : hole ∈ D := by simp only [hole,D,mem_Icc];omega
  rw [m]
  rw [←sum_erase_add _ (fun i => i) mem] at full
  change _ = _ * z - 2 * hole
  linarith only [full]

def jumpIndex (p q : ℕ) (h : ℤ) : ℤ := (p:ℤ)+q+p+7+h*((p:ℤ)+q+4)

lemma riseMoment (s : σ) {A : Finset ℤ}
    (ini : Icc (0:ℤ) (0+p+q+2) ⊆ A)
    (fin : Icc h (h+↑(p+q)+↑(2:ℕ)+2) ⊆ A) :
    mom A (absAt (pair s (p+q) 2) h)-mom A (input s p q) = jumpIndex p q h := by
  have f := fullMoment s fin
  have i := fullMoment s ini
  unfold input jumpIndex
  push_cast at *
  linarith only [f,i]

lemma indexSize (p q : ℕ) (h : ℤ) : min p q ≤ (jumpIndex p q h).natAbs := by
  unfold jumpIndex
  rcases le_or_gt (-1) h with le|lt
  · have := mul_le_mul_of_nonneg_right le (by omega : (0:ℤ) ≤ p+q+4)
    omega
  have := mul_le_mul_of_nonneg_right (by omega : h ≤ -2) (by omega : (0:ℤ) ≤ p+q+4)
  omega
#print axioms riseMoment
end Productive

-- ===== TwinFamily =====
namespace Productive
open Sesame7Cuts Excursion DoubleCuts Finset Directional
set_option autoImplicit false
set_option maxHeartbeats 3800000
variable {k : ℕ} {M T : Machine (Fin k)} {s f : Fin k}
         {p q : ℕ} {h : ℤ} {l : Log (Fin k)}

/-- Cofinal agreement on *some* long updates. The second table is not
assumed to solve any part of the Goldbach problem by itself. -/
def Cofinal (M T : Machine (Fin k)) (s : Fin k) : Prop :=
  ∀ N : ℕ, ∃ p q : ℕ, N ≤ p ∧ N ≤ q ∧ ∃ (h : ℤ) (l : Log (Fin k)),
    Raise M s p q h l ∧ Raise T s p q h l

lemma big (g : Rules M s f) (fam : Cofinal M T s) (v w : ℕ) :
    ∃ p q : ℕ, 2 ≤ p ∧ 2 ≤ q ∧ ∃ (h : ℤ) (l : Log (Fin k)),
       Raise T s p q h l ∧ v*(p+q+h.natAbs)+w < l.length := by
  let D := 4*v+1
  let B := surcharge (capacity M) (rightStates M).card D D
  obtain ⟨p,q,hi,lo,h,l,P,U⟩ := fam (B+Exterior.budget k (2*v)+10*v+2*w+2)
  have hp : 2 ≤ p := by omega
  have hq : 2 ≤ q := by omega
  refine ⟨p,q,hp,hq,h,l,U,?_⟩
  have A := chargeAll g hp hq P le_rfl le_rfl D D
  have R := Exterior.bound g (show 1 ≤ p+q by omega) le_rfl P (2*v)
  change (p+1)*D+(q+1)*D ≤ l.length+B at A
  change 2*v*h.natAbs ≤ l.length+Exterior.budget k (2*v)+2*v*(max (p+q) (p+q+2)+2) at R
  rw [max_eq_right (by omega : p+q ≤ p+q+2)] at R
  unfold D at A
  rw [show (p+1)*(4*v+1)+(q+1)*(4*v+1)=4*(v*p)+4*(v*q)+8*v+p+q+2 by ring] at A
  rw [show 2*v*(p+q+2+2) = 2*(v*p)+2*(v*q)+8*v by ring,
      show 2*v*h.natAbs=2*(v*h.natAbs) by ring] at R
  rw [Nat.mul_add,Nat.mul_add]
  omega

theorem noLinear (g : Rules M s f) (fam : Cofinal M T s) (a b c d r : ℤ)
    (form : ∀ {p q : ℕ}, 2 ≤ p → 2 ≤ q → ∀ h l, Raise T s p q h l →
      r*l.length = a*h + b*p + c*q + d) : r=0 := by
  by_contra ne
  let v := a.natAbs + b.natAbs + c.natAbs
  obtain ⟨p,q,hp,hq,h,l,U,L⟩ := big g fam v d.natAbs
  have lo := Nat.mul_le_mul_right l.length (show 1 ≤ r.natAbs by omega)
  have first : l.length ≤ (r*(l.length:ℤ)).natAbs := by
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    simpa only [one_mul] using lo
  rw [form hp hq h l U] at first
  have upper := (first.trans (Int.natAbs_add_le _ _)).trans
    (Nat.add_le_add_right (Int.natAbs_add_le _ _) _)
  have bound := upper.trans (Nat.add_le_add_right (Nat.add_le_add_right (Int.natAbs_add_le _ _) _) _)
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at bound
  have u := Nat.mul_le_mul_right h.natAbs (by unfold v;omega : a.natAbs ≤ v)
  have t := Nat.mul_le_mul_right p (by unfold v;omega : b.natAbs ≤ v)
  have x := Nat.mul_le_mul_right q (by unfold v;omega : c.natAbs ≤ v)
  rw [Nat.mul_add,Nat.mul_add] at L
  omega

lemma advanceCharge {a b c : ℤ} (co : Cob T s (fun e => a*Move e-b*Ink e-c))
    (hp : 2 ≤ p) (hq : 2 ≤ q) (P : Raise T s p q h l) :
    a*h=b*2+c*(l.length:ℤ) := by
  have t := sums co hp hq (show 1 ≤ p+q by omega) le_rfl P
  rwa [show (↑(p+q):ℤ)+↑(2:ℕ)-↑p-q=2 by omega] at t

lemma across {a b c : ℤ} (g : Rules M s f) (fam : Cofinal M T s)
    (co : Cob T s (fun e => a*Move e-b*Ink e-c)) : c=0 := by
  apply noLinear g fam a 0 0 (-(b*2))
  intro p q hp hq h l P
  linarith only [advanceCharge co hp hq P]

lemma familyInd (g : Rules M s f) (fam : Cofinal M T s) : Independent T s := by
  intro a b H
  have co : Cob T s (fun e => 0*Move e-(-a)*Ink e-(-b)) := by
    simpa only [zero_mul,neg_mul,zero_sub,neg_neg,zero_add,sub_neg_eq_add] using H
  have z := across g fam co
  obtain ⟨p,q,hp,hq,h,l,_,P⟩ := fam 2
  have e := advanceCharge co hp hq P
  rw [z] at e
  exact ⟨by linarith only [e],neg_eq_zero.mp z⟩
#print axioms noLinear
end Productive

-- ===== TwinRank =====
namespace Productive
open Sesame7Cuts Excursion DoubleCuts Finset
set_option autoImplicit false
set_option maxHeartbeats 4500000
variable {k : ℕ} {M T : Machine (Fin k)} {s f : Fin k}
         {p q : ℕ} {h a b d u v : ℤ} {l : Log (Fin k)} {V : Fin k → ℤ}

lemma equation (law : Glue T s a b V)
    (co : Cob T s (fun e => d*driftCost b V e-u*Ink e-v))
    (hp : 2 ≤ p) (hq : 2 ≤ q) (P : Raise T s p q h l) :
    d*(2*a*jumpIndex p q h-4*b-4*V s)-2*u = v*(l.length:ℤ) := by
  have frame : Cob T s (fun e => a*Move e-b*Ink e-0) := by
    refine ⟨V,?_⟩;simpa only [Glue,sub_zero] using law
  have hh := advanceCharge frame hp hq P
  rw [zero_mul,add_zero] at hh
  obtain ⟨W,spec⟩ := co
  let F (A : Finset ℤ) (x : Point (Fin k)) := d*adjust a b V A x-u*mass A x
  have localStep (x y : Point (Fin k)) (j : Jump T x y) (U : Used T s (edge x y))
      (A : Finset ℤ) (ins : x.h ∈ A) : F A y - F A x = v + W x.q - W y.q := by
    have m := (jumpMass j ins).1
    have val := correct law j U ins
    have t := spec _ U
    change d*driftCost b V (edge x y)-u*(edge x y).ink-v=W x.q-W y.q at t
    unfold F
    linear_combination t + d*val - u*m
  obtain ⟨A,S,E⟩ := integrate W v F localStep (start s hp hq) P
    (endAt s (by omega : 1 ≤ p+q) le_rfl h)
    (Icc (0:ℤ) (0+p+q+2) ∪ Icc h (h+↑(p+q)+↑(2:ℕ)+2))
  have J := riseMoment s (subset_union_left.trans S) (subset_union_right.trans S)
  unfold F adjust locked at E
  rw [sub_eq_iff_eq_add.mp J] at E
  unfold input at E
  rw [total (subset_union_right.trans S),total (subset_union_left.trans S)] at E
  simp only [absAt,pair,mul_zero,hh] at E
  push_cast at E
  linear_combination E

lemma lastIndependent (g : Rules M s f) (fam : Cofinal M T s) (law : Glue T s a b V)
    (ne : a≠0) (co : Cob T s (fun e => d*driftCost b V e-u*Ink e-v)) : d = 0 := by
  have frame : Cob T s (fun e => a*Move e-b*Ink e-0) := by
    refine ⟨V,?_⟩;simpa only [Glue,sub_zero] using law
  have no : v=0 := by
    apply noLinear g fam 0 (4*d*a+4*d*b) (2*d*a+4*d*b)
      (14*d*a+12*d*b-4*d*V s-2*u)
    intro p q hp hq h l path
    have e := equation law co hp hq path
    unfold jumpIndex at e
    have m := advanceCharge frame hp hq path
    rw [←e]
    linear_combination 2*d*((p:ℤ)+q+4)*m
  subst v
  by_contra bad
  let N := (4*d*b+4*d*V s+2*u).natAbs+2
  obtain ⟨p,q,hp,hq,h,l,_,path⟩ := fam N
  have e := equation law co (by unfold N at hp;omega) (by unfold N at hq;omega) path
  have eq : (2*d*a)*jumpIndex p q h=4*d*b+4*d*V s+2*u := by linear_combination e
  have K := congrArg Int.natAbs eq
  rw [Int.natAbs_mul] at K
  have pos := Int.natAbs_pos.mpr (mul_ne_zero (mul_ne_zero (by decide : (2:ℤ) ≠ 0) bad) ne)
  have lb := Nat.mul_le_mul_right (jumpIndex p q h).natAbs (show 1 ≤ (2*d*a).natAbs by omega)
  have sz := indexSize p q h
  unfold N at hp hq
  omega

theorem forkFamily (g : Rules M s f) (fam : Cofinal M T s) :
    ∃ i j : Fin k, i≠j ∧ Fork T s i ∧ Fork T s j := by
  by_contra no
  obtain ⟨i,hit,mono⟩ : ∃ i, (i=s ∨ Fork T s i) ∧ Mono T s i := by
    by_cases some : ∃ j, Fork T s j
    · obtain ⟨j,F⟩ := some
      refine ⟨j,.inr F,?_⟩
      intro u v U V ne same
      by_contra bad
      exact no ⟨u.src,j,ne,⟨u,v,U,V,rfl,same.symm,bad⟩,F⟩
    refine ⟨s,.inl rfl,?_⟩
    intro u v U V _ same
    by_contra bad
    exact some ⟨u.src,u,v,U,V,rfl,same.symm,bad⟩
  have ind := familyInd g fam
  obtain ⟨a,b,c,ne,co⟩ := dependent mono hit ind Move
  have z := across g fam co
  subst c
  obtain ⟨V,H⟩ := co
  have locked : Glue T s a b V := by simpa only [Glue,sub_zero] using H
  obtain ⟨d,u,v,nz,cost⟩ := dependent mono hit ind (driftCost b V)
  exact nz (lastIndependent g fam locked ne cost)
#print axioms forkFamily
end Productive

-- ===== Block18 =====
-- ====== Orbit18 ======
/- Deterministic motion inside an interval.
No bound on time or on the number of excursions is assumed. -/
namespace Corridor
open Sesame7Cuts
set_option autoImplicit false
set_option maxHeartbeats 1800000

abbrev Loc (σ : Type) := σ × ℤ
structure Driver (σ : Type) where
  nextState : σ → σ
  dir : σ → ℤ
  unit : ∀ s, dir s = 1 ∨ dir s = -1

variable {σ : Type} (F : Driver σ) (x : Loc σ)
def move : Loc σ := (F.nextState x.1, x.2 + F.dir x.1)
def walk (n : ℕ) := (move F)^[n] x
def shift (d : ℤ) : Loc σ := (x.1,x.2+d)
def edge : ℤ × σ := (max x.2 (move F x).2,(move F x).1)
def stroll (F : Driver σ) (x : Loc σ) : ℕ → Log σ
  | 0 => []
  | n+1 => edge F x :: stroll F (move F x) n

@[simp] lemma zero : walk F x 0 = x := rfl
lemma step (n : ℕ) : walk F x (n+1) = move F (walk F x n) :=
  Function.iterate_succ_apply' _ _ _
lemma first (n : ℕ) : walk F x (n+1) = walk F (move F x) n := rfl
lemma add (m n : ℕ) : walk F x (m+n) = walk F (walk F x m) n := by
  rw [Nat.add_comm]
  exact Function.iterate_add_apply _ _ _ _

lemma move_shift (d : ℤ) : move F (shift x d) = shift (move F x) d := by
  refine Prod.ext rfl ?_
  simp only [move,shift]
  omega

lemma walk_shift (d : ℤ) (n : ℕ) :
    walk F (shift x d) n = shift (walk F x n) d := by
  induction n with
  | zero => rfl
  | succ n ih => rw [step,step,ih,move_shift]

lemma walk_bounds (n : ℕ) :
    x.2-n ≤ (walk F x n).2 ∧ (walk F x n).2 ≤ x.2+n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [step]
    simp only [move]
    have := F.unit (walk F x n).1
    omega

lemma stroll_add (m n : ℕ) :
    stroll F x (m+n) = stroll F x m ++ stroll F (walk F x m) n := by
  induction m generalizing x with
  | zero => simp [stroll]
  | succ m ih => rw [Nat.succ_add,stroll,stroll,first,ih,List.cons_append]

lemma word_append (l r : Log σ) (a : ℤ) :
    word a (l++r) = word a l ++ word a r := List.filterMap_append

lemma stroll_shift (a d : ℤ) (n : ℕ) :
    word (a+d) (stroll F (shift x d) n) = word a (stroll F x n) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [stroll,stroll,word_cons,word_cons,move_shift,ih]
    have A : (edge F (shift x d)).1 = (edge F x).1+d := by
      unfold edge
      rw [move_shift]
      simp only [shift]
      omega
    have B : (edge F (shift x d)).2 = (edge F x).2 := rfl
    simp only [A,B,add_left_inj]

lemma stroll_left (a : ℤ) (n : ℕ) (h : ∀ i ≤ n, (walk F x i).2 < a) :
    word a (stroll F x n) = [] := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have e : (edge F x).1 < a := max_lt (h 0 (by omega)) (h 1 (by omega))
    rw [stroll,word_cons,ite_eq_right e.ne]
    exact ih _ (fun i lo => h (i+1) (by omega))

lemma stroll_right (a : ℤ) (n : ℕ) (h : ∀ i ≤ n, a ≤ (walk F x i).2) :
    word a (stroll F x n) = [] := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have e : a < (edge F x).1 := by
      have i : a ≤ x.2 := h 0 (by omega)
      have j : a ≤ x.2 + F.dir x.1 := h 1 (by omega)
      have := F.unit x.1
      simp only [edge,move]
      omega
    rw [stroll,word_cons,ite_eq_right e.ne']
    exact ih _ (fun i lo => h (i+1) (by omega))

variable {F x} {m n : ℕ} {d : ℤ}
lemma inherited (p : walk F x m = shift x d) (i : ℕ) :
    walk F (walk F x i) m = shift (walk F x i) d := by
  rw [← add,Nat.add_comm,add,p,walk_shift]

lemma runs (p : walk F x m = shift x d) (i : ℕ) :
    walk F x (m*i) = shift x (d*i) := by
  induction i with
  | zero => simp [shift]
  | succ i ih =>
    rw [Nat.mul_succ,add,ih,walk_shift,p]
    simp [shift]
    ring

/-- Any slice of at most u periods moves by between 0 and u*d, up to
    the less-than-one-period initial or final fluctuation. -/
lemma excursion (p : walk F x m = shift x d) (pos : 0 < m) (u : ℕ)
    (h : n ≤ m*u) :
    x.2 + min 0 (d*u) - m < (walk F x n).2 ∧
    (walk F x n).2 < x.2 + max 0 (d*u) + m := by
  obtain ⟨v,w,eq,lt⟩ : ∃ v w, n=m*v+w ∧ w<m :=
    ⟨n/m,n%m,(Nat.div_add_mod _ _).symm,Nat.mod_lt _ pos⟩
  have vu : v ≤ u := Nat.le_of_mul_le_mul_left (by omega : m*v ≤ m*u) pos
  have vu' : (v:ℤ) ≤ u := by omega
  have B : min 0 (d*u) ≤ d*v ∧ d*v ≤ max 0 (d*u) := by
    rcases le_total 0 d with e|e
    · have a := mul_le_mul_of_nonneg_left vu' e
      have b := mul_nonneg e (Int.natCast_nonneg v)
      omega
    · have a := mul_le_mul_of_nonpos_left vu' e
      have b := mul_nonpos_of_nonpos_of_nonneg e (Int.natCast_nonneg v)
      omega
  rw [eq,add,runs p,walk_shift]
  simp only [shift]
  have := walk_bounds F x w
  omega

#print axioms excursion
end Corridor

-- ====== Aligned ======
namespace Corridor
open Sesame7Cuts
set_option autoImplicit false
set_option maxHeartbeats 2100000
variable {σ : Type} {F : Driver σ} {x : Loc σ} {m n u : ℕ} {d a b : ℤ}

def Far (h : ℤ) (m : ℕ) (a b : ℤ) := h+m ≤ min a b ∨ max a b + m ≤ h+1
lemma flip (h : Far x.2 m a b) : Far x.2 m b a := by
  rwa [Far,min_comm,max_comm,← Far]

lemma startClear (p : walk F x m = shift x d) (pos : 0 < m)
    (align : d=0 ∨ d*u=b-a) (h : n ≤ m*u) (off : Far x.2 m a b) :
    word b (stroll F x n) = [] := by
  have eq : d*u=0 ∨ d*u=b-a := align.imp (fun t => by rw [t,zero_mul]) id
  rcases off with left|right
  · apply stroll_left
    intro i lo
    have := excursion p pos u (lo.trans h)
    omega
  · apply stroll_right
    intro i lo
    have := excursion p pos u (lo.trans h)
    omega

lemma endClear (p : walk F x m = shift x d) (pos : 0 < m)
    (align : d=0 ∨ d*u=b-a) (h : n ≤ m*u) (off : Far (walk F x n).2 m a b) :
    word a (stroll F x n) = [] := by
  have fact (i) (le : i ≤ n) :
      (walk F x i).2 + min 0 (d*u) - m < (walk F x n).2 ∧
      (walk F x n).2 < (walk F x i).2 + max 0 (d*u) + m := by
    have q := excursion (inherited p i) pos u (show n-i ≤ m*u by omega)
    rwa [← add,Nat.add_sub_of_le le] at q
  have eq : d*u=0 ∨ d*u=b-a := align.imp (fun t => by rw [t,zero_mul]) id
  rcases off with left|right
  · apply stroll_left
    intro i lo
    have := fact i lo
    omega
  · apply stroll_right
    intro i lo
    have := fact i lo
    omega

theorem aligned (p : walk F x m = shift x d) (pos : 0 < m)
    (align : d*u=b-a) (off : Far x.2 m a b) (last : Far (walk F x n).2 m a b) :
    word a (stroll F x n) = word b (stroll F x n) := by
  by_cases small : n ≤ m*u
  · exact (endClear p pos (.inr align) small last).trans
      (startClear p pos (.inr align) small off).symm
  let i := n-m*u
  have total : i+m*u=n := by unfold i;omega
  have e : Far (walk F (walk F x i) (m*u)).2 m a b := by rwa [← add,total]
  have lhs : word a (stroll F x n) = word a (stroll F x i) := by
    rw [← total,stroll_add,word_append,
      endClear (inherited p i) pos (.inr align) le_rfl e,List.append_nil]
  rw [lhs,← total,Nat.add_comm i,stroll_add,word_append,
    startClear p pos (.inr align) le_rfl off,List.nil_append,runs p]
  have t := stroll_shift F x a (d*u) i
  rw [show a+d*u=b by omega] at t
  exact t.symm

theorem periodic {D : ℕ} (p : walk F x m = shift x d) (pos : 0 < m)
    (div : d ≠ 0 → d.natAbs ∣ D) (diff : b=a+D)
    (off : Far x.2 m a b) (last : Far (walk F x n).2 m a b) :
    word a (stroll F x n) = word b (stroll F x n) := by
  by_cases dz : d = 0
  · have le : n ≤ m*n := Nat.le_mul_of_pos_left _ pos
    exact (endClear p pos (.inl dz) le last).trans
      (startClear p pos (.inl dz) le off).symm
  obtain ⟨u,rfl⟩ := div dz
  rw [Nat.cast_mul] at diff
  rcases lt_or_gt_of_ne dz with h|h
  · have e : (d.natAbs:ℤ) = -d := by omega
    rw [e,neg_mul] at diff
    exact (aligned p pos (show d*u=a-b by omega) (flip off) (flip last)).symm
  · have e : (d.natAbs:ℤ) = d := by omega
    rw [e] at diff
    exact aligned p pos (show d*u=b-a by omega) off last

#print axioms periodic
end Corridor

-- ====== Landau18 ======
/- Maximal lcm of a finite set of positive integers of sum at most 18.
The recursion visits subsets in decreasing order and never calls a solver. -/
namespace Corridor
open Finset
set_option autoImplicit false
set_option maxHeartbeats 3000000

def reach : ℕ → ℕ → ℕ → ℕ
  | 0, _, z => z
  | j+1, s, z =>
    if j+1 ≤ s then
      max (reach j s z) (reach j (s-(j+1)) (Nat.lcm z (j+1)))
    else reach j s z

theorem pack {n s z : ℕ} {A : Finset ℕ} (hz : 0 < z) (hs : (∑ i ∈ A, i) ≤ s)
    (top : ∀ i ∈ A, i ≤ n) :
    ∃ d : ℕ, 0 < d ∧ d ≤ reach n s z ∧ z ∣ d ∧ ∀ i ∈ A, i ≠ 0 → i ∣ d := by
  induction n generalizing s z A with
  | zero =>
    exact ⟨z,hz,le_rfl,dvd_refl _,fun i hi ne => absurd (Nat.eq_zero_of_le_zero (top i hi)) ne⟩
  | succ n ih =>
    by_cases H : n+1 ∈ A
    · have e := add_sum_erase A (fun i => i) H
      have h : n+1 ≤ s := by omega
      obtain ⟨d,hp,le,dz,dv⟩ := ih (s:=s-(n+1)) (A:=A.erase (n+1))
        (Nat.lcm_pos hz (Nat.succ_pos n)) (by omega) (by
          intro i hi
          obtain ⟨ne,b⟩ := mem_erase.mp hi
          have := top _ b
          omega)
      refine ⟨d,hp,?_,dvd_trans (Nat.dvd_lcm_left _ _) dz,?_⟩
      · rw [reach,ite_eq_left h];exact le_max_of_le_right le
      · intro i hi pos
        by_cases e : i=n+1
        · rw [e];exact dvd_trans (Nat.dvd_lcm_right _ _) dz
        · exact dv i (mem_erase.mpr ⟨e,hi⟩) pos
    · have l (i) (hi : i ∈ A) : i ≤ n := by
        have := top _ hi
        have : i ≠ n+1 := by rintro rfl;contradiction
        omega
      obtain ⟨d,hp,le,dz,dv⟩ := ih hz hs l
      refine ⟨d,hp,?_,dz,dv⟩
      rw [reach]
      split
      · exact le_max_of_le_left le
      · exact le

set_option maxRecDepth 12000 in
theorem order18 : reach 18 18 1 = 210 := by decide +kernel

theorem budget {A : Finset ℕ} (hs : (∑ i ∈ A, i) ≤ 18) :
    ∃ D : ℕ, 0 < D ∧ D ≤ 210 ∧ ∀ i ∈ A, i ≠ 0 → i ∣ D := by
  have ub : ∀ i ∈ A, i ≤ 18 :=
    fun i hi => by have := add_sum_erase A (fun j => j) hi;omega
  obtain ⟨d,h,l,_,ok⟩ := pack (z:=1) (by omega) hs ub
  exact ⟨d,h,by rwa [order18] at l,ok⟩

#print axioms budget
end Corridor

-- ====== Cycles18 ======
namespace Corridor
open Finset
set_option autoImplicit false
set_option maxHeartbeats 2500000
variable {σ : Type} [DecidableEq σ] {F : Driver σ} {x : Loc σ}
         {S U V : Finset σ} {m k : ℕ}

def Stable (F : Driver σ) (S : Finset σ) : Prop :=
  ∀ i ∈ S, F.nextState i ∈ S

structure Circuit (F : Driver σ) (S : Finset σ) : Prop where
  nonempty : S.Nonempty
  closed : Stable F S
  covers : ∀ A : Finset σ, Stable F A → ∀ i ∈ S, i ∈ A → S ⊆ A

omit [DecidableEq σ] in
lemma preserved (st : Stable F S) (hx : x.1 ∈ S) (n : ℕ) :
    (walk F x n).1 ∈ S := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [step];exact st _ ih

def orbit (F : Driver σ) (x : Loc σ) (m : ℕ) :=
  (range m).image (fun n => (walk F x n).1)

lemma isCircuit (pos : 0 < m) (cl : (walk F x m).1 = x.1) :
    Circuit F (orbit F x m) := by
  refine ⟨⟨x.1,mem_image.mpr ⟨0,mem_range.mpr pos,rfl⟩⟩,?_,?_⟩
  · intro i hi
    obtain ⟨n,h,rfl⟩ := mem_image.mp hi
    have nn := mem_range.mp h
    have eq : F.nextState (walk F x n).1 = (walk F x (n+1)).1 := by rw [step];rfl
    rw [eq]
    by_cases e : n+1=m
    · rw [e,cl]
      exact mem_image.mpr ⟨0,mem_range.mpr pos,rfl⟩
    · exact mem_image.mpr ⟨_,mem_range.mpr (by omega : n+1<m),rfl⟩
  · intro A st i hi hx j hj
    obtain ⟨n,h,rfl⟩ := mem_image.mp hi
    obtain ⟨p,_,rfl⟩ := mem_image.mp hj
    have a := preserved (x:=walk F x n) st hx (m-n)
    rw [← add,Nat.add_sub_of_le (mem_range.mp h).le,cl] at a
    exact preserved st a p

def drift (F : Driver σ) (S : Finset σ) : ℤ := ∑ i ∈ S, F.dir i

lemma charge (F : Driver σ) (S : Finset σ) : (drift F S).natAbs ≤ S.card := by
  unfold drift
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S ni ih =>
    rw [sum_insert ni,card_insert_of_notMem ni]
    have := F.unit i
    omega

lemma allocate (F : Driver σ) (U : Finset σ) :
    ∃ A : Finset ℕ, (∑ i ∈ A, i) ≤ U.card ∧
    ∀ S ⊆ U, Circuit F S → (drift F S).natAbs ∈ A := by
  induction n : U.card using Nat.strong_induction_on generalizing U with
  | ind n ih =>
    by_cases any : ∃ S ⊆ U, Circuit F S
    · obtain ⟨S,su,c⟩ := any
      have card := card_sdiff_add_card_eq_card su
      have ss := card_pos.mpr c.nonempty
      obtain ⟨A,pay,g⟩ := ih (U\S).card (by omega) (U\S) rfl
      let d := (drift F S).natAbs
      refine ⟨insert d A,?_,?_⟩
      · have h : d ≤ S.card := charge _ _
        by_cases hd : d ∈ A
        · rw [insert_eq_of_mem hd]
          omega
        · rw [sum_insert hd];omega
      · intro V vu v
        by_cases eq : S=V
        · subst V;exact mem_insert_self _ _
        · have sub : V ⊆ U\S := by
            intro i hi
            refine mem_sdiff.mpr ⟨vu hi,fun x => eq ?_⟩
            exact Subset.antisymm (c.covers V v.closed i x hi) (v.covers S c.closed i hi x)
          exact mem_insert_of_mem (g V sub v)
    · exact ⟨∅,by simp,fun S su c => (any ⟨S,su,c⟩).elim⟩

lemma driftOrbit (inj : Set.InjOn (fun i => (walk F x i).1) ↑(range m)) :
    (walk F x m).2 = x.2 + drift F (orbit F x m) := by
  rw [drift,orbit,sum_image inj]
  clear inj
  induction m with
  | zero => simp
  | succ m ih =>
    rw [step,sum_range_succ]
    simp only [move,ih,add_assoc]

lemma repeats (F : Driver (Fin k)) (x : Loc (Fin k)) :
    ∃ j m : ℕ, 0 < m ∧ j+m ≤ k ∧ ∃ S : Finset (Fin k), Circuit F S ∧
      walk F (walk F x j) m = shift (walk F x j) (drift F S) := by
  classical
  let P := fun v : ℕ => v ≤ k ∧ ∃ i < v, (walk F x i).1 = (walk F x v).1
  have any : ∃ v, P v := by
    by_contra bad
    have inj : Function.Injective (fun i : Fin (k+1) => (walk F x i.val).1) := by
      intro i j h
      apply Fin.ext
      rcases lt_trichotomy i.val j.val with lt|eq|gt
      · exact (bad ⟨j.val,by omega,i.val,lt,h⟩).elim
      · exact eq
      · exact (bad ⟨i.val,by omega,j.val,gt,h.symm⟩).elim
    have e := Fintype.card_le_of_injective _ inj
    simp at e
  let v := Nat.find any
  have top : P v := Nat.find_spec any
  obtain ⟨le,i,lt,e⟩ := top
  let u := v-i
  have pos : 0 < u := by unfold u;omega
  have sum : i+u=v := by unfold u;omega
  have cl : (walk F (walk F x i) u).1 = (walk F x i).1 := by rw [← add,sum,e]
  refine ⟨i,u,pos,by omega,_,isCircuit pos cl,Prod.ext cl (driftOrbit ?_)⟩
  have unique (a b : ℕ) (ha : a < b) (hb : b < u)
      (z : (walk F (walk F x i) a).1 = (walk F (walk F x i) b).1) : False := by
    rw [← add,← add] at z
    exact Nat.find_min any (show i+b < v by omega) ⟨by omega,i+a,by omega,z⟩
  intro a ha b hb ab
  have aa := mem_range.mp ha
  have bb := mem_range.mp hb
  rcases lt_trichotomy a b with l|eq|g
  · exact (unique _ _ l bb ab).elim
  · exact eq
  · exact (unique _ _ g aa ab.symm).elim

theorem common (F : Driver (Fin k)) (hk : k ≤ 18) :
    ∃ D : ℕ, 0 < D ∧ D ≤ 210 ∧
    ∀ x : Loc (Fin k), ∃ j m : ℕ, 0 < m ∧ j+m ≤ k ∧
      ∃ d : ℤ, walk F (walk F x j) m = shift (walk F x j) d ∧ (d ≠ 0 → d.natAbs ∣ D) := by
  obtain ⟨A,pay,g⟩ := allocate F univ
  rw [card_univ,Fintype.card_fin] at pay
  obtain ⟨D,h,l,b⟩ := budget (pay.trans hk)
  refine ⟨D,h,l,fun x => ?_⟩
  obtain ⟨j,m,pos,u,S,c,t⟩ := repeats F x
  exact ⟨j,m,pos,u,_,t,fun ne => b _ (g S (subset_univ _) c) (by omega)⟩

#print axioms common
end Corridor

-- ====== Pieces18 ======
namespace Corridor
open Sesame7Cuts
set_option autoImplicit false
set_option maxHeartbeats 2100000
variable {σ : Type} {F : Driver σ} {x y z : Loc σ} {a b : ℤ} {k D n : ℕ}
         {l : Log σ}

/-- Outside a corridor the control may be arbitrary. Inside, movement
    depends on the state alone, but writes are completely unrestricted. -/
inductive Pieces (F : Driver σ) (L H : ℤ) :
    Loc σ → Log σ → Loc σ → Prop where
| nil (x : Loc σ) : Pieces F L H x [] x
| push {x y z : Loc σ} {l : Log σ} :
    (y.2 = x.2 + 1 ∨ y.2 = x.2 - 1) →
    (L ≤ x.2 → x.2 < H → y = move F x) →
    Pieces F L H y l z → Pieces F L H x ((max x.2 y.2,y.1)::l) z

lemma chunk {L H : ℤ} (w : Pieces F L H x l z)
    (out : z.2 < L ∨ H ≤ z.2) :
    ∃ i t, l = stroll F x i ++ t ∧
      ((walk F x i).2 < L ∨ H ≤ (walk F x i).2) ∧
      Pieces F L H (walk F x i) t z := by
  induction w with
  | nil x => exact ⟨0,[],rfl,out,.nil _⟩
  | @push x y z l adj reg w ih =>
    by_cases inside : L ≤ x.2 ∧ x.2 < H
    · obtain rfl := reg inside.1 inside.2
      obtain ⟨i,t,h,a,p⟩ := ih out
      exact ⟨i+1,t,by rw [stroll,List.cons_append,h];rfl,a,p⟩
    · exact ⟨0,_,rfl,by rw [zero];omega,.push adj reg w⟩

lemma quiet {j m : ℕ} {d : ℤ} (pos : 0 < m) (total : j+m ≤ k)
    (p : walk F (walk F x j) m = shift (walk F x j) d)
    (div : d ≠ 0 → d.natAbs ∣ D) (e : b = a+D)
    (off : x.2 ≤ a-k ∨ b+k-1 ≤ x.2)
    (out : (walk F x n).2 < a-k ∨ b+k ≤ (walk F x n).2) :
    word a (stroll F x n) = word b (stroll F x n) := by
  have clear (t : ℕ) (ht : t ≤ j) (v : ℤ) (lo : a ≤ v) (hi : v ≤ b) :
      word v (stroll F x t) = [] := by
    rcases off with left|right
    · apply stroll_left
      intro i h
      have := walk_bounds F x i
      omega
    · apply stroll_right
      intro i h
      have := walk_bounds F x i
      omega
  by_cases small : n ≤ j
  · rw [clear _ small a (by omega) (by omega),clear _ small b (by omega) (by omega)]
  have start : Far (walk F x j).2 m a b := by
    have := walk_bounds F x j
    unfold Far
    omega
  have last : Far (walk F (walk F x j) (n-j)).2 m a b := by
    rw [← add,Nat.add_sub_of_le (by omega)]
    unfold Far
    omega
  have eq := periodic p pos div e start last
  rw [← Nat.add_sub_of_le (show j ≤ n by omega),stroll_add,word_append,word_append,
    clear _ le_rfl a (by omega) (by omega),clear _ le_rfl b (by omega) (by omega),eq]

def Good (F : Driver σ) (k D : ℕ) : Prop :=
  ∀ x : Loc σ, ∃ j m : ℕ, 0 < m ∧ j+m ≤ k ∧
    ∃ d : ℤ, walk F (walk F x j) m = shift (walk F x j) d ∧ (d ≠ 0 → d.natAbs ∣ D)

lemma silent (g : Good F k D) (pos : 0 < k) (e : b=a+D)
    (P : Pieces F (a-k) (b+k) x l z) (off : x.2 < a-k ∨ b+k ≤ x.2)
    (out : z.2 < a-k ∨ b+k ≤ z.2) : word a l = word b l := by
  induction len : l.length using Nat.strong_induction_on generalizing x l with
  | ind n ih =>
    cases P with
    | nil => rfl
    | @push x y z l adj reg P =>
      have cutA : (max x.2 y.2,y.1).1 ≠ a := by dsimp;omega
      have cutB : (max x.2 y.2,y.1).1 ≠ b := by dsimp;omega
      rw [word_cons,ite_eq_right cutA,word_cons,ite_eq_right cutB]
      obtain ⟨i,t,rfl,far,later⟩ := chunk P out
      rw [word_append,word_append]
      obtain ⟨j,m,pm,cap,d,cy,div⟩ := g y
      have early := quiet pm cap cy div e (by omega) far
      have low : t.length < n := by simp only [List.length_cons,List.length_append] at *;omega
      rw [early,ih _ low later far rfl]

#print axioms silent
end Corridor

-- ====== Signal18 ======
namespace Corridor
open Sesame7Cuts
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {σ : Type} {M : Machine σ} {x y z c u v : Point σ} {l : Log σ} {L H : ℤ}

def pos (c : Point σ) : Loc σ := (c.q,c.h)
def response (c u : Point σ) : σ × ℤ := (u.q,u.h-c.h)
def Seen (M : Machine σ) (x : Point σ) (l : Log σ) (z c v : Point σ) : Prop :=
  ∃ w r, l=w++ed c v::r ∧ Path M x w c ∧ Jump M c v ∧ Path M v r z

def Use (M : Machine σ) (x : Point σ) (l : Log σ) (z : Point σ)
    (L H : ℤ) (c v : Point σ) : Prop :=
  Seen M x l z c v ∧ L ≤ c.h ∧ c.h < H

/-- Both symbol values occur in the same state inside the given block,
    and the bit actually changes the next state or the motion. -/
def Branch (M : Machine σ) (x : Point σ) (l : Log σ) (z : Point σ)
    (L H : ℤ) : Prop :=
  ∃ c u d v, Use M x l z L H c u ∧ Use M x l z L H d v ∧
    c.q=d.q ∧ c.t c.h ≠ d.t d.h ∧ response c u ≠ response d v

private lemma adjacent (j : Jump M x y) : y.h=x.h+1 ∨ y.h=x.h-1 := by
  obtain ⟨_,r,_,h,_⟩ := j
  cases r <;> simp_all [sub_eq_add_neg]

lemma same_action {d : Point σ} (h : Jump M c u) (g : Jump M d v)
    (q : c.q = d.q) (eq : c.t c.h = d.t d.h) :
    response c u = response d v := by
  obtain ⟨i,r,step1,h1,_⟩ := h
  obtain ⟨j,t,step2,h2,_⟩ := g
  have e : cell M c = cell M d := by unfold cell;rw [q,eq]
  rw [e,step2] at step1
  obtain ⟨_,hrr⟩ := Prod.mk.inj (Option.some.inj step1)
  obtain ⟨rfl,hq⟩ := Prod.mk.inj hrr
  unfold response
  rw [hq,h1,h2]
  simp

lemma choose_driver (b : ¬ Branch M x l z L H) :
    ∃ F : Driver σ, ∀ c v, Use M x l z L H c v → pos v = move F (pos c) := by
  classical
  have select (q : σ) : ∃ u : σ × ℤ, (u.2 = 1 ∨ u.2 = -1) ∧
      ∀ c v, Use M x l z L H c v → c.q = q → response c v = u := by
    by_cases yes : ∃ c v, Use M x l z L H c v ∧ c.q = q
    · obtain ⟨d,w,⟨⟨a,r,eq,p,j,t⟩,lo,hi⟩,hq⟩ := yes
      refine ⟨response d w,by have := (adjacent j);unfold response;dsimp;omega,?_⟩
      rintro c v ⟨⟨a',r',eq',p',j',t'⟩,lo',hi'⟩ cq
      have h := cq.trans hq.symm
      by_contra diff
      exact b ⟨c,v,d,w,⟨⟨a',r',eq',p',j',t'⟩,lo',hi'⟩,⟨⟨a,r,eq,p,j,t⟩,lo,hi⟩,h,
        fun same => diff (same_action j' j h same),diff⟩
    · exact ⟨(q,1),Or.inl rfl,fun c v h he => (yes ⟨c,v,h,he⟩).elim⟩
  choose d hd g using select
  refine ⟨⟨fun i => (d i).1,fun i => (d i).2,hd⟩,?_⟩
  intro c v seen
  have e := g c.q c v seen rfl
  unfold response at e
  simp only [pos,move,← e]
  congr 1
  omega

lemma fromPath (F : Driver σ) (p : Path M x l z)
    (acts : ∀ c v, Use M x l z L H c v → pos v = move F (pos c)) :
    Pieces F L H (pos x) l (pos z) := by
  induction p with
  | nil => exact .nil _
  | @more x y z l j t ih =>
    refine Pieces.push (y:=pos y) (adjacent j) (fun lo hi => acts _ _
      ⟨⟨[],l,rfl,.nil _,j,t⟩,lo,hi⟩) (ih ?_)
    rintro c v ⟨⟨a,r,eq,p,w,u⟩,lo,hi⟩
    exact acts c v ⟨⟨ed x y::a,r,by rw [List.cons_append,eq],.more j p,w,u⟩,lo,hi⟩

lemma nested {A B : ℤ} (b : Branch M x l z L H) (lo : A ≤ L) (hi : H ≤ B) :
    Branch M x l z A B := by
  obtain ⟨c,u,d,v,⟨s,m,n⟩,⟨t,i,j⟩,h⟩ := b
  exact ⟨c,u,d,v,⟨s,by omega,by omega⟩,⟨t,by omega,by omega⟩,h⟩

#print axioms choose_driver
end Corridor

-- ===== Branch18 =====
namespace Corridor
open Sesame7Cuts DoubleCuts Excursion Finset
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {k p q i j D : ℕ} {M : Machine (Fin k)} {s f : Fin k}
         {h L : ℤ} {l : Log (Fin k)}

/-- Lay disjoint intervals of 246 cells in the two input blocks.
Skip cell 0 and the separator, so the computation starts outside. -/
def count (p q : ℕ) := p/246 + (q+1)/246
def low (p i : ℕ) : ℤ :=
  if i < p/246 then 1+246*(i:ℤ) else p+2+246*((i:ℤ)-(p/246:ℕ))

lemma spread (p : ℕ) (h : i < j) : low p i+246 ≤ low p j := by
  unfold low
  split_ifs <;> omega

def fits (p q : ℕ) (L : ℤ) :=
  (1 ≤ L ∧ L+246 ≤ (p:ℤ)+1) ∨ ((p:ℤ)+2 ≤ L ∧ L+246 ≤ (p:ℤ)+q+3)

lemma room (hi : i < count p q) : fits p q (low p i) := by
  unfold count at hi
  unfold fits low
  split <;> omega

def safe (p q : ℕ) (h L : ℤ) :=
  (h < L ∨ L+246 ≤ h) ∧
  (L+228 ≤ h+p+q+1 ∨ h+p+q+5 ≤ L+18)

lemma spare (hi : i < count p q) (hj : j < count p q) (o : i < j) :
    safe p q h (low p i) ∨ safe p q h (low p j) := by
  have i' := room hi
  have j' := room hj
  have ij := spread p o
  unfold fits at *
  unfold safe
  omega

lemma zones (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hf : safe p q h L) (hd : D ≤ 210) :
    zone true (p+q-2) h (L+18) = zone true (p+q-2) h (L+18+D) := by
  unfold safe at hf
  simp only [zone,↓reduceIte]
  split_ifs <;> omega

lemma branching (g : Rules M s f) (hk : k ≤ 18) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (path : Path M (input s p q) l (absAt (pair s (p+q) 2) h))
    (space : fits p q L) (hf : safe p q h L) :
    Branch M (input s p q) l (absAt (pair s (p+q) 2) h) L (L+246) := by
  by_contra no
  obtain ⟨F,pick⟩ := choose_driver no
  obtain ⟨D,po,ub,cycle⟩ := common F hk
  have dom := fromPath (L:=L+18-k) (H:=L+18+D+k) F path (by
    rintro c v ⟨a,t,u⟩
    exact pick c v ⟨a,by omega,by omega⟩)
  have k0 : 0 < k := Nat.zero_lt_of_lt s.isLt
  have meet : word (L+18) l = word (L+18+D) l := by
    refine silent (D:=D) (k:=k) cycle k0 rfl dom ?_ ?_
    · simp only [pos,input,absAt]
      unfold fits at space
      omega
    · simp only [pos,absAt]
      unfold safe at hf
      omega
  have eq := zones hp hq hf ub
  rcases space with left|right
  · exact both (side:=true) g hp hq path (by simp only [band,↓reduceIte];omega) po eq meet
  · exact both (side:=false) g hp hq path
      (by simp only [band,Bool.false_eq_true,↓reduceIte];omega) po eq meet

open Classical in
noncomputable def active (M : Machine (Fin k)) (s : Fin k) (p q : ℕ)
    (l : Log (Fin k)) (h : ℤ) : Finset ℕ :=
  (range (count p q)).filter fun i =>
    Branch M (input s p q) l (absAt (pair s (p+q) 2) h) (low p i) (low p i+246)

theorem force (g : Rules M s f) (hk : k ≤ 18) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (path : Path M (input s p q) l (absAt (pair s (p+q) 2) h)) :
    count p q ≤ (active M s p q l h).card + 1 := by
  classical
  let A := active M s p q l h
  have sub : A ⊆ range (count p q) := filter_subset _ _
  have few : ((range (count p q)) \ A).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨ii,ni⟩ := mem_sdiff.mp hi
    obtain ⟨jj,nj⟩ := mem_sdiff.mp hj
    have x := mem_range.mp ii
    have y := mem_range.mp jj
    have bad : ¬safe p q h (low p i) :=
      fun a => ni (mem_filter.mpr ⟨ii,branching g hk hp hq path (room x) a⟩)
    have bad' : ¬safe p q h (low p j) :=
      fun a => nj (mem_filter.mpr ⟨jj,branching g hk hp hq path (room y) a⟩)
    rcases lt_trichotomy i j with o|e|o
    · exact ((spare x y o).elim bad bad').elim
    · exact e
    · exact ((spare y x o).elim bad' bad).elim
  have size := card_sdiff_add_card_eq_card sub
  rw [card_range] at size
  change count p q ≤ A.card+1
  omega

#print axioms branching
#print axioms force
end Corridor

-- ===== Erase18 =====
namespace Corridor
open Sesame7Cuts DoubleCuts Excursion Finset
set_option autoImplicit false
set_option maxHeartbeats 2200000
variable {σ : Type} {T : Machine σ} {x y z u v : Point σ} {l r : Log σ}

lemma attach (p : Path T x l y) (q : Path T y r z) : Path T x (l++r) z := by
  induction p with
  | nil => exact q
  | more j _ ih => exact .more j (ih q)

def Erasure (T : Machine σ) (x : Point σ) (l : Log σ) (z : Point σ) (i : ℤ) : Prop :=
  x.t i = true ∧ ∃ c v, Seen T x l z c v ∧ c.h = i ∧ c.t i=true ∧ v.t i=false

lemma lost {i : ℤ} (p : Path T x l y) (q : Path T y r z)
    (a : x.t i = true) (b : y.t i = false) : Erasure T x (l++r) z i := by
  induction p with
  | nil => simp_all
  | @more x v y t j p ih =>
    by_cases same : v.t i=true
    · obtain ⟨_,c,w,⟨α,β,eq,p',u',v'⟩,pos,one,f⟩ := ih q same b
      exact ⟨a,c,w,⟨ed x v::α,β,by rw [List.cons_append,List.cons_append,eq],
        .more j p',u',v'⟩,pos,one,f⟩
    · have atI : x.h = i := by
        by_contra ne
        exact same ((j.same (Ne.symm ne)).trans a)
      exact ⟨a,x,v,⟨[],_,rfl,.nil _,j,attach p q⟩,atI,a,Bool.eq_false_iff.mpr same⟩

lemma vacated {L H : ℤ} (e : Branch T x l z L H)
    (all : ∀ i, L ≤ i → i < H → x.t i = true) :
    ∃ i, L ≤ i ∧ i < H ∧ Erasure T x l z i := by
  obtain ⟨c,v,d,w,⟨⟨a,b,eq,p,s,q⟩,lo,hi⟩,⟨⟨a',b',eq',p',s',q'⟩,lo',hi'⟩,_,ne,_⟩ := e
  by_cases h : c.t c.h = true
  · have f : d.t d.h = false := Bool.eq_false_iff.mpr (fun t => ne (h.trans t.symm))
    rw [eq']
    exact ⟨d.h,lo',hi',lost p' (.more s' q') (all _ lo' hi') f⟩
  · rw [eq]
    exact ⟨c.h,lo,hi,lost p (.more s q) (all _ lo hi) (Bool.eq_false_iff.mpr h)⟩

variable {k p q i j : ℕ} {M : Machine (Fin k)} {s f : Fin k}
         {h : ℤ} {w : Log (Fin k)}
open Classical in
noncomputable def erased (M : Machine (Fin k)) (s : Fin k) (p q : ℕ)
    (w : Log (Fin k)) (h : ℤ) : Finset ℤ :=
  (Icc 1 ((p:ℤ)+q+2)).filter
    (Erasure M (input s p q) w (absAt (pair s (p+q) 2) h))

theorem distinguish : (active M s p q w h).card ≤ (erased M s p q w h).card := by
  classical
  let A := active M s p q w h
  let B := erased M s p q w h
  have per (i : ↥A) : ∃ j ∈ B, low p i ≤ j ∧ j < low p i + 246 := by
    have hi := mem_filter.mp i.property
    have slots := room (mem_range.mp hi.1)
    unfold fits at slots
    obtain ⟨j,lo,up,g⟩ := vacated hi.2 (by
      intro u a b
      simp only [input,absAt,pair,decide_eq_true_eq]
      omega)
    exact ⟨j,mem_filter.mpr ⟨mem_Icc.mpr (by omega),g⟩,lo,up⟩
  choose fmem belongs lower upper using per
  let u : ↥A → ↥B := fun i => ⟨fmem i,belongs i⟩
  have inj : Function.Injective u := by
    intro i j e
    have eq : fmem i = fmem j := congrArg Subtype.val e
    have a := lower i
    have b := upper i
    have c := lower j
    have d := upper j
    rcases lt_trichotomy i.val j.val with l|r|g
    · have := spread p l;omega
    · exact Subtype.ext r
    · have := spread p g;omega
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective u inj

theorem footPrint (g : Rules M s f) (hk : k ≤ 18) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (path : Path M (input s p q) w (absAt (pair s (p+q) 2) h)) :
    p/246 + (q+1)/246 ≤ (erased M s p q w h).card+1 :=
  (force g hk hp hq path).trans (Nat.add_le_add_right distinguish 1)

theorem million (g : Rules M s f) (hk : k ≤ 18)
    (path : Path M (input s 2 1000003) w (absAt (pair s (2+1000003) 2) h)) :
    4064 ≤ (active M s 2 1000003 w h).card ∧
    4064 ≤ (erased M s 2 1000003 w h).card := by
  have a := force g hk (by decide : 2 ≤ 2) (by decide : 2 ≤ 1000003) path
  have b := footPrint g hk (by decide : 2 ≤ 2) (by decide : 2 ≤ 1000003) path
  unfold count at a
  omega

#print axioms footPrint
#print axioms million
end Corridor

-- ===== TwinUse =====
namespace Productive
open Sesame7Cuts Excursion DoubleCuts Finset
set_option autoImplicit false
set_option maxHeartbeats 3600000
variable {σ : Type} {T : Machine σ} {s i : σ}
         {x y : Point σ} {l : Log σ}

/-- The read really occurs, with the whole trajectory as its witness. -/
def Seen (M : Machine σ) (x : Point σ) (l : Log σ) (y : Point σ) (i : σ) (b : Bool) : Prop :=
  ∃ z w, Corridor.Seen M x l y z w ∧ z.q=i ∧ z.t z.h=b

def Turns (M : Machine σ) (x : Point σ) (l : Log σ) (y : Point σ) (i : σ) : Prop :=
  Seen M x l y i false ∧ Seen M x l y i true ∧
    action M i false ≠ action M i true

open Classical in
noncomputable def mask (M : Machine σ) (x : Point σ) (l : Log σ) (y : Point σ) :
    Machine σ := fun i =>
  (if Seen M x l y i false then (M i).1 else none,
   if Seen M x l y i true then (M i).2 else none)

lemma replay (P : Path T x l y) (U : Machine σ)
    (cover : ∀ z w, Corridor.Seen T x l y z w → cell U z = cell T z) :
    Path U x l y := by
  induction P with
  | nil => exact .nil _
  | @more a b c k J P ih =>
    have h := cover a b ⟨[],_,rfl,.nil _,J,P⟩
    have h' : Jump U a b := by unfold Jump;rw [h];exact J
    refine .more h' (ih ?_)
    rintro z w ⟨u,v,E,p,j,t⟩
    exact cover z w ⟨ed a b::u,v,by rw [List.cons_append,E],.more J p,j,t⟩

lemma copied (P : Path T x l y) : Path (mask T x l y) x l y := by
  classical
  apply replay P
  intro z w j
  have R : Seen T x l y z.q (z.t z.h) := ⟨z,w,j,rfl,rfl⟩
  cases h : z.t z.h <;>rw [h] at R <;>simp [cell,h,mask,R]

lemma usedMove {e : Edge σ} (U : Used T s e) : e.move ≠ 0 := by
  obtain ⟨v,w,_,j,_,rfl⟩ := U
  have h := j.adj
  change w.h-v.h≠0
  omega

lemma reveal {b : Bool} (U : Used (mask T x l y) s (action (mask T x l y) i b)) :
    Seen T x l y i b ∧ action (mask T x l y) i b = action T i b := by
  classical
  have ne := usedMove U
  have saw : Seen T x l y i b := by
    by_contra no
    cases b <;>simp [action,mask,no] at ne
  refine ⟨saw,?_⟩
  cases b <;>simp [action,mask,saw]

lemma turn (F : Fork (mask T x l y) s i) : Turns T x l y i := by
  obtain ⟨x',y',ne⟩ := reads F
  obtain ⟨A,a⟩ := reveal x'
  obtain ⟨B,b⟩ := reveal y'
  exact ⟨A,B,by rw [←a,←b];exact ne⟩

variable {k : ℕ} {M : Machine (Fin k)} {e f : Fin k}

theorem cutoff (g : Rules M e f) :
    ∃ B : ℕ, ∀ p q : ℕ, B ≤ p → B ≤ q → ∀ h l, Raise M e p q h l →
      ∀ W : Machine (Fin k), Raise W e p q h l →
      ∃ i j : Fin k, i≠j ∧ Fork W e i ∧ Fork W e j := by
  classical
  have per (W : Machine (Fin k)) : ∃ B : ℕ, ∀ p q : ℕ, B ≤ p → B ≤ q →
      ∀ h l, Raise M e p q h l → Raise W e p q h l →
      ∃ i j : Fin k, i≠j ∧ Fork W e i ∧ Fork W e j := by
    by_cases fam : Cofinal M W e
    · exact ⟨0,fun _ _ _ _ _ _ _ _ => forkFamily g fam⟩
    unfold Cofinal at fam
    push Not at fam
    obtain ⟨N,P⟩ := fam
    exact ⟨N,fun p q hp hq h l A V => (P p q hp hq h l A V).elim⟩
  choose bound ack using per
  refine ⟨univ.sup bound,?_⟩
  intro p q hp hq h l A W V
  have hi := le_sup (f:=bound) (s:=univ) (mem_univ W)
  exact ack W p q (hi.trans hp) (hi.trans hq) h l A V

theorem twoAtOnce (g : Rules M e f) :
    ∃ B : ℕ, ∀ p q : ℕ, B ≤ p → B ≤ q → ∀ h l, Raise M e p q h l →
      ∃ i j : Fin k, i≠j ∧
        Turns M (input e p q) l (absAt (pair e (p+q) 2) h) i ∧
        Turns M (input e p q) l (absAt (pair e (p+q) 2) h) j := by
  obtain ⟨B,P⟩ := cutoff g
  refine ⟨B,?_⟩
  intro p q hp hq h l A
  obtain ⟨i,j,ne,U,V⟩ := P p q hp hq h l A _ (copied A)
  exact ⟨i,j,ne,turn U,turn V⟩

lemma noStop (g : Rules M e f) : ¬ Fork M e f := by
  intro H
  have ne := usedMove (reads H).1
  have stop : (M f).1=none := by simpa [step,out] using g.halt 0
  simp [action,stop] at ne

theorem minimum (g : Rules M e f) : 3 ≤ k := by
  obtain ⟨i,j,ne,F,G⟩ := twoForks g
  have i0 : i ≠ f := fun eq => noStop g (eq ▸ F)
  have j0 : j ≠ f := fun eq => noStop g (eq ▸ G)
  have c : (insert i ({j,f} : Finset (Fin k))).card = 3 := by simp [i0,j0,ne]
  have u := card_le_univ (insert i ({j,f} : Finset (Fin k)))
  rw [c,Fintype.card_fin] at u
  exact u

#print axioms twoAtOnce
#print axioms minimum
end Productive

-- ===== Wide =====
namespace Productive.Wide
open Sesame7Cuts Excursion DoubleCuts Finset Directional
set_option autoImplicit false
set_option maxHeartbeats 3800000
variable {k : ℕ} {M T : Machine (Fin k)} {s f : Fin k}
         {p q : ℕ} {h : ℤ} {l : Log (Fin k)}

/-- Cofinal agreement on *some* long updates. The second table is not
assumed to solve any part of the Goldbach problem by itself. -/
def Cofinal (M T : Machine (Fin k)) (s : Fin k) : Prop :=
  ∀ N : ℕ, ∃ p q : ℕ, 2 ≤ p ∧ 2 ≤ q ∧ N ≤ p+q ∧ ∃ (h : ℤ) (l : Log (Fin k)),
    Raise M s p q h l ∧ Raise T s p q h l

lemma big (g : Rules M s f) (fam : Cofinal M T s) (v w : ℕ) :
    ∃ p q : ℕ, 2 ≤ p ∧ 2 ≤ q ∧ ∃ (h : ℤ) (l : Log (Fin k)),
       Raise T s p q h l ∧ v*(p+q+h.natAbs)+w < l.length := by
  let D := 4*v+1
  let B := surcharge (capacity M) (rightStates M).card D D
  obtain ⟨p,q,hp,hq,hi,h,l,P,U⟩ := fam (B+Exterior.budget k (2*v)+10*v+2*w+2)
  refine ⟨p,q,hp,hq,h,l,U,?_⟩
  have A := chargeAll g hp hq P le_rfl le_rfl D D
  have R := Exterior.bound g (show 1 ≤ p+q by omega) le_rfl P (2*v)
  change (p+1)*D+(q+1)*D ≤ l.length+B at A
  change 2*v*h.natAbs ≤ l.length+Exterior.budget k (2*v)+2*v*(max (p+q) (p+q+2)+2) at R
  rw [max_eq_right (by omega : p+q ≤ p+q+2)] at R
  unfold D at A
  rw [show (p+1)*(4*v+1)+(q+1)*(4*v+1)=4*(v*p)+4*(v*q)+8*v+p+q+2 by ring] at A
  rw [show 2*v*(p+q+2+2) = 2*(v*p)+2*(v*q)+8*v by ring,
      show 2*v*h.natAbs=2*(v*h.natAbs) by ring] at R
  rw [Nat.mul_add,Nat.mul_add]
  omega

theorem noLinear (g : Rules M s f) (fam : Cofinal M T s) (a b c d r : ℤ)
    (form : ∀ {p q : ℕ}, 2 ≤ p → 2 ≤ q → ∀ h l, Raise T s p q h l →
      r*l.length = a*h + b*p + c*q + d) : r=0 := by
  by_contra ne
  let v := a.natAbs + b.natAbs + c.natAbs
  obtain ⟨p,q,hp,hq,h,l,U,L⟩ := big g fam v d.natAbs
  have lo := Nat.mul_le_mul_right l.length (show 1 ≤ r.natAbs by omega)
  have first : l.length ≤ (r*(l.length:ℤ)).natAbs := by
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    simpa only [one_mul] using lo
  rw [form hp hq h l U] at first
  have upper := (first.trans (Int.natAbs_add_le _ _)).trans
    (Nat.add_le_add_right (Int.natAbs_add_le _ _) _)
  have bound := upper.trans (Nat.add_le_add_right (Nat.add_le_add_right (Int.natAbs_add_le _ _) _) _)
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at bound
  have u := Nat.mul_le_mul_right h.natAbs (by unfold v;omega : a.natAbs ≤ v)
  have t := Nat.mul_le_mul_right p (by unfold v;omega : b.natAbs ≤ v)
  have x := Nat.mul_le_mul_right q (by unfold v;omega : c.natAbs ≤ v)
  rw [Nat.mul_add,Nat.mul_add] at L
  omega

lemma across {a b c : ℤ} (g : Rules M s f) (fam : Cofinal M T s)
    (co : Cob T s (fun e => a*Move e-b*Ink e-c)) : c=0 := by
  apply noLinear g fam a 0 0 (-(b*2))
  intro p q hp hq h l P
  linarith only [advanceCharge co hp hq P]

lemma familyInd (g : Rules M s f) (fam : Cofinal M T s) : Independent T s := by
  intro a b H
  have co : Cob T s (fun e => 0*Move e-(-a)*Ink e-(-b)) := by
    simpa only [zero_mul,neg_mul,zero_sub,neg_neg,zero_add,sub_neg_eq_add] using H
  have z := across g fam co
  obtain ⟨p,q,hp,hq,_,h,l,_,P⟩ := fam 2
  have e := advanceCharge co hp hq P
  rw [z] at e
  exact ⟨by linarith only [e],neg_eq_zero.mp z⟩
#print axioms noLinear
end Productive.Wide

-- ===== Crowd =====
namespace Productive.Wide
open Sesame7Cuts Excursion DoubleCuts Finset PairOrder
set_option autoImplicit false
set_option maxHeartbeats 4000000
variable {σ : Type} {T M : Machine σ} {s : σ} {x y : Point σ} {l : Log σ}
def Part (T M : Machine σ) := ∀ x y, Jump T x y → Jump M x y
lemma Part.path (sub : Part T M) (U : Path T x l y) : Path M x l y := by
  induction U with
  | nil => exact .nil _
  | more e _ ih => exact .more (sub _ _ e) ih

/-- A return to a head-state pair could only have changed the tape.
Say the used portion of the graph forbids that change. -/
def Rigid (T : Machine σ) (s : σ) : Prop :=
  ∀ x l y, Before T s x → Path T x l y → After T s y →
    x.q=y.q → x.h=y.h → x=y

lemma cutPool (sub : Part T M) (rigid : Rigid T s)
    (P : Path T x l y) (start : Before T s x) (last : After T s y) (no : ¬ Hit M (rel y) (rel y))
    (a : ℤ) (S : Finset (σ × ℤ))
    (pool : ∀ c u, Corridor.Seen T x l y c u → (ed c u).1=a → (c.q,c.h) ∈ S) :
    (word a l).length ≤ S.card := by
  classical
  induction P generalizing S with
  | nil => simp
  | @more x m y l j P ih =>
    have mid := moreB start (Path.more j (.nil _))
    have root : Corridor.Seen T x (ed x m::l) y x m := ⟨[],_,rfl,.nil _,j,P⟩
    have rest (c u) (A : Corridor.Seen T m l y c u) (atCut : (ed c u).1=a) :
        (c.q,c.h) ∈ S ∧ (c.q,c.h)≠(x.q,x.h) := by
      obtain ⟨v,w,e,p,d,r⟩ := A
      constructor
      · apply pool c u _ atCut
        exact ⟨ed x m::v,w,by rw [List.cons_append,e],.more j p,d,r⟩
      rintro eq
      obtain ⟨hq,hh⟩ := Prod.mk.inj eq
      have eqx := rigid x _ c start (.more j p) (moreA (.more d r) last) hq.symm hh.symm
      subst c
      have cyc := (sub.path (Path.more j p)).relative
      exact no (transfer ⟨_,by simp,cyc⟩ ⟨_,(sub.path (.more d r)).relative⟩)
    rw [word_cons]
    split
    · rename_i h
      have H := ih mid last no (S.erase (x.q,x.h))
        (fun c u A d => mem_erase.mpr ⟨(rest c u A d).2,(rest c u A d).1⟩)
      have atRoot := pool x m root h
      rw [card_erase_of_mem atRoot] at H
      have z := card_pos.mpr ⟨_,atRoot⟩
      rw [List.length_cons]
      omega
    exact ih mid last no S (fun c u A d => (rest c u A d).1)

variable {k : ℕ} {U V : Machine (Fin k)} {e f : Fin k}
theorem flexible (g : Rules U e f) (sub : Part V U) (fam : Cofinal U V e) : ¬Rigid V e := by
  classical
  intro rigid
  let bag := ((univ : Finset Bool) ×ˢ range 6) ×ˢ words k (2*k+1)
  obtain ⟨p,q,hp,hq,big,h,l,P,W⟩ := fam (bag.card+1)
  have no : ¬Hit U (rel (absAt (pair e (p+q) 2) h)) (rel (absAt (pair e (p+q) 2) h)) := by
    rw [rel_abs];exact noLoop g (by omega) le_rfl
  have cap (a : ℤ) : (word a l).length < 2*k+1 := by
    let S : Finset (Fin k × ℤ) := univ ×ˢ ({a-1,a} : Finset ℤ)
    have H := cutPool sub rigid W (Productive.start _ hp hq) (endAt _ (by omega) le_rfl _) no a S
    have t : ∀ c u, Corridor.Seen V (input e p q) l (absAt (pair e (p+q) 2) h) c u →
        (ed c u).1=a → (c.q,c.h) ∈ S := by
      rintro c u ⟨_,_,_,_,j,_⟩ eq
      have := j.adj
      change max c.h u.h=a at eq
      simp only [S,mem_product,mem_univ,true_and,mem_insert,mem_singleton]
      omega
    have n : S.card = k*2 := by
      simp [S,show a-1≠a by omega]
    have := H t
    omega
  have many : (range (p+q+2)).card ≤ bag.card := by
    apply card_le_card_of_injOn fun i =>
      ((part p i,zone true (p+q-2) h (DoubleCuts.x i)),word (DoubleCuts.x i) l)
    · intro i _
      refine mem_product.mpr ⟨mem_product.mpr ⟨mem_univ _,mem_range.mpr ?_⟩,words_mem _ (cap _)⟩
      simp only [zone,↓reduceIte];split_ifs <;>omega
    intro i hi j hj eq
    obtain ⟨a,wordEq⟩ := Prod.mk.inj eq
    obtain ⟨side,region⟩ := Prod.mk.inj a
    rcases lt_trichotomy i j with t|t|t
    · exact (ordered g hp hq P t (mem_range.mp hj) side region wordEq).elim
    · exact t
    exact (ordered g hp hq P t (mem_range.mp hi) side.symm region.symm wordEq.symm).elim
  rw [card_range] at many
  omega
#print axioms flexible
end Productive.Wide

-- ===== Spatial =====
/-! Preserve the position of every elementary charge. One copy of
X^j means one unit at address j. Coefficients are ordinary integers. -/
namespace Productive.Wide
open Sesame7Cuts Excursion DoubleCuts Finset
set_option autoImplicit false
set_option maxHeartbeats 3500000
variable {σ : Type} {T M : Machine σ} {s : σ} {x y : Point σ} {l : Log σ}

abbrev LX := LaurentPolynomial ℤ
noncomputable def X (i : ℤ) : LX := LaurentPolynomial.T i
@[simp] lemma X_zero : X 0=1 := LaurentPolynomial.T_zero
lemma X_add (i j : ℤ) : X (i+j) = X i * X j := LaurentPolynomial.T_add _ _
lemma pow_k (i : ℤ) (n : ℕ) : X i ^ n = X (n*i) := LaurentPolynomial.T_pow _ _
lemma Xcoeff (j i : ℤ) : (X j).coeff i = if j=i then 1 else 0 :=
  LaurentPolynomial.T_apply _ _
lemma Xnz (i : ℤ) : X i ≠ 0 := by
  intro h
  have e := Xcoeff i i
  rw [h] at e
  simp at e
lemma Xin : Function.Injective X := by
  intro i j e
  by_contra ne
  have E := congrArg (fun a : LX => a.coeff j) e
  simp [Xcoeff,ne] at E
lemma Xone {i : ℤ} : X i=1 ↔ i=0 := by rw [←X_zero];exact Xin.eq_iff

noncomputable def aug : LX →+* ℤ := LaurentPolynomial.eval₂ (RingHom.id _) 1
@[simp] lemma Xaug (i : ℤ) : aug (X i)=1 := by
  simp [X,aug,LaurentPolynomial.eval₂_T]
noncomputable def geo (n : ℕ) := ∑ i ∈ range n, X i
lemma geo_m (n : ℕ) : geo n * (X 1-1) = X n-1 := by
  induction n with
  | zero => simp [geo]
  | succ n ih =>
    simp only [geo,sum_range_succ] at *
    rw [add_mul,ih,Nat.cast_succ,X_add]
    ring
@[simp] lemma geo_aug (n : ℕ) : aug (geo n) = n := by simp [geo]

noncomputable def marks (A : Finset ℤ) (x : Point σ) :=
  ∑ i ∈ A, if x.t i then X i else 0
lemma sample {i : ℤ} {A : Finset ℤ} (u : i ∈ A) (x : Point σ) :
    (marks A x).coeff i = bit (x.t i) := by
  rw [marks,AddMonoidAlgebra.coeff_sum,Finsupp.coe_finsetSum,Finset.sum_apply,sum_eq_single_of_mem i u]
  · split <;>simp_all [Xcoeff,bit]
  intro j _ ne
  split <;>simp [Xcoeff,ne]

lemma marksJump (j : Jump T x y) {A : Finset ℤ} (touch : x.h ∈ A) :
    marks A y - marks A x = X x.h * ((Ink (edge x y) : ℤ) : LX) := by
  unfold marks
  rw [←sum_sub_distrib,sum_eq_single_of_mem x.h touch]
  · change _ = X x.h * ((bit (y.t x.h)-bit (x.t x.h) : ℤ) : LX)
    cases y.t x.h <;>cases x.t x.h <;>simp [bit]
  intro i _ n
  rw [j.same n,sub_self]

lemma shape {p q : ℕ} {h : ℤ} {A : Finset ℤ} (s : σ)
    (visit : Icc h (h+p+q+2) ⊆ A) :
    marks A (absAt (pair s p q) h) = X h*(geo (p+q+3)-X ((p:ℤ)+1)) := by
  let D := Icc h (h+p+q+2)
  let hole := h+p+1
  have fil : A.filter (fun i => (absAt (pair s p q) h).t i = true) = D.erase hole := by
    ext j
    have h1 : (absAt (pair s p q) h).t j = true ↔ j ∈ D.erase hole := by
      simp only [D,hole,mem_erase,mem_Icc,absAt,pair,decide_eq_true_eq]
      omega
    rw [mem_filter,h1]
    exact and_iff_right_of_imp (fun g => visit (mem_erase.mp g).2)
  have slice : (∑ j ∈ D,X j) = X h * geo (p+q+3) := by
    unfold geo
    rw [mul_sum]
    refine sum_bij' (fun j _ => (j-h).toNat) (fun i _ => h+i) ?_ ?_ ?_ ?_ ?_
    all_goals
      intro i hi
      simp only [D,mem_Icc,mem_range] at *
      first | omega | rw [←X_add,show h+↑(i-h).toNat=i by omega]
  have m : marks A (absAt (pair s p q) h) = ∑ i ∈ D.erase hole, X i := by
    rw [←fil,sum_filter]
    rfl
  have mem : hole ∈ D := by simp only [hole,D,mem_Icc];omega
  rw [m,mul_sub,←slice,←X_add,←add_assoc,←sum_erase_add _ X mem]
  exact (add_sub_cancel_right _ _).symm

end Productive.Wide

-- ===== Transport =====
namespace Productive.Wide
open Sesame7Cuts Excursion DoubleCuts Finset
set_option autoImplicit false
set_option maxHeartbeats 4000000
variable {σ : Type} {T : Machine σ} {s : σ} {x y : Point σ} {l : Log σ}
         {a b : LX} {V : σ → LX}

/-- A translation-covariant additive law on actual edges. -/
def Law (T : Machine σ) (s : σ) (a b : LX) (V : σ → LX) : Prop :=
  ∀ e, Used T s e → a + b * (Ink e : LX) = V e.src - X e.move * V e.dst

lemma pass (law : Law T s a b V) (ini : Before T s x) (p : Path T x l y) (fin : After T s y) :
    ∃ (C : LX) (R : Finset ℤ), aug C=l.length ∧ ∀ A : Finset ℤ, R ⊆ A →
    a*C + b*(marks A y - marks A x) = X x.h*V x.q-X y.h*V y.q := by
  induction p with
  | nil => exact ⟨0,∅,by simp,fun _ _ => by ring⟩
  | @more x z y l j P ih =>
    obtain ⟨C,R,c,h⟩ := ih (moreB ini (.more j (.nil _))) fin
    refine ⟨X x.h+C,insert x.h R,?_,?_⟩
    · rw [map_add,Xaug,c,List.length_cons,Nat.cast_succ,add_comm]
    intro A sub
    have I := law _ ⟨x,z,ini,j,moreA P fin,rfl⟩
    change a + b * (Ink (edge x z) : LX) = V x.q-X (z.h-x.h)*V z.q at I
    have H := h A (fun _ hi => sub (mem_insert_of_mem hi))
    have H' := marksJump j (sub (mem_insert_self _ _))
    have D : X z.h = X x.h * X (z.h-x.h) := by rw [←X_add];congr 1;omega
    rw [D] at H
    linear_combination H + b*H' + X x.h*I

lemma freezes (law : Law T s 0 b V) (nb : b≠0) : Rigid T s := by
  intro x l y ini p fin state pos
  obtain ⟨C,R,_,P⟩ := pass law ini p fin
  have tape : x.t=y.t := by
    funext i
    have E := P (insert i R) (subset_insert _ _)
    rw [state,pos,sub_self,zero_mul,zero_add] at E
    have match0 := sub_eq_zero.mp ((mul_eq_zero.mp E).resolve_left nb)
    have eq := congrArg (fun A : LX => A.coeff i) match0
    simp only [sample (mem_insert_self i R)] at eq
    cases a : x.t i <;>cases b : y.t i <;>simp_all [bit]
  cases x;cases y; simp_all

noncomputable def changeTape (p q : ℕ) (h : ℤ) :=
  X h*(geo (p+q+5)-X (↑(p+q)+1)) - (geo (p+q+3)-X ((p:ℤ)+1))

variable {k : ℕ} {M : Machine (Fin k)} {e : Fin k} {φ : Fin k → LX}
lemma formula (law : Law M e a b φ) {p q : ℕ} {h : ℤ} {l : Log (Fin k)}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (run1 : Raise M e p q h l) :
    ∃ C : LX, aug C=l.length ∧ a*C + b*changeTape p q h = (1-X h)*φ e := by
  obtain ⟨C,R,N,P⟩ := pass law (start e hp hq) run1 (endAt e (by omega) le_rfl h)
  let S := Icc (0:ℤ) (0+p+q+2) ∪ Icc h (h+↑(p+q)+↑(2:ℕ)+2)
  have K := P (S∪R) subset_union_right
  unfold input at K
  have init : Icc (0:ℤ) (0+p+q+2) ⊆ S∪R :=
    (show _ ⊆ S from subset_union_left).trans subset_union_left
  have over : Icc h (h+↑(p+q)+↑(2:ℕ)+2) ⊆ S∪R :=
    (show _ ⊆ S from subset_union_right).trans subset_union_left
  rw [shape e over,shape e init,X_zero,one_mul] at K
  change a*C + b*changeTape p q h = X 0*φ e-X h*φ e at K
  rw [X_zero,←sub_mul] at K
  exact ⟨C,N,K⟩
#print axioms formula
end Productive.Wide

-- ===== Spectrum =====
namespace Productive.Wide
open Sesame7Cuts Excursion DoubleCuts Finset
set_option autoImplicit false
set_option maxHeartbeats 4500000
variable {σ : Type} {T : Machine σ} {s z : σ}

noncomputable def folder (C : Edge σ → LX) (z0 : LX) (L : List (Edge σ)) :=
  L.foldr (fun e w => C e + X e.move * w) z0

open Classical in
lemma eliminate (mono : Mono T s z) (hz : z=s ∨ Fork T s z) (C : Edge σ → LX) (z0 : LX) :
    ∃ (P : σ → LX) (u : Bool → LX),
      (∀ q, C=(fun _ => 0) → z0≠0 → P q≠0) ∧
      ∀ e, ∀ U : Used T s e, C e = P e.src-X e.move*P e.dst +
        if e.src=z then u (select U) else 0 := by
  let R (q : σ) := if h : ∃ L, Road T s z q L then h.choose else []
  have exactR {q L} (p : Road T s z q L) : R q = L := by
    dsimp [R]
    split
    · rename_i h;exact oneRoad mono h.choose_spec p
    exact (by rename_i h;exact (h ⟨L,p⟩).elim)
  let P (q : σ) := folder C z0 (R q)
  let u (b : Bool) := C (action T z b)+X (action T z b).move*P (action T z b).dst - P z
  refine ⟨P,u,?_,?_⟩
  · intro q cz nz
    unfold P folder
    rw [cz]
    induction R q with
    | nil => exact nz
    | cons e l ih =>
      rw [List.foldr_cons,zero_add]
      exact mul_ne_zero (Xnz _) ih
  intro e U
  split
  · rename_i h
    have a := selected U
    rw [h]
    unfold u
    rw [h] at a
    rw [←a]
    ring
  rename_i h
  obtain ⟨L,H⟩ := access hz U
  dsimp only [P,folder]
  rw [exactR H,exactR (.cons U h H),List.foldr_cons]
  ring

variable {k : ℕ} {M U : Machine (Fin k)} {e f v : Fin k}
lemma discounted (g : Rules M e f) (sub : Part U M) (fam : Cofinal M U e)
    (mono : Mono U e v) (hz : v=e ∨ Fork U e v)
    (shift : ∃ (p q : ℕ) (h : ℤ) (l : Log (Fin k)), 2 ≤ p ∧ 2 ≤ q ∧
      h ≠ 0 ∧ Raise U e p q h l) :
    ∃ (a b : LX) (V : Fin k → LX), a≠0 ∧ Law U e a b V := by
  obtain ⟨P,m,_,R⟩ := eliminate mono hz (fun z => (Ink z : LX)) 0
  obtain ⟨Q,t,nz,S⟩ := eliminate mono hz (fun _ => 0) 1
  obtain ⟨H,d,_,G⟩ := eliminate mono hz (fun _ => 1) 0
  have nt : ¬(∀ i, t i=0) := by
    intro bad
    have law : Law U e 0 0 Q := by
      intro z Z
      have N := S z Z
      simpa only [bad,ite_self,add_zero,zero_mul] using N
    obtain ⟨p,q,h,l,hp,hq,ne,W⟩ := shift
    obtain ⟨_,_,K⟩ := formula law hp hq W
    have nq := nz e rfl one_ne_zero
    rw [zero_mul,zero_mul,zero_add,eq_comm] at K
    exact ne (Xone.mp (sub_eq_zero.mp ((mul_eq_zero.mp K).resolve_right nq)).symm)
  have cancel (a b : LX) (h : ∀ i, a*m i + b*t i = 0) : a=0 := by
    have law : Law U e 0 a (fun q => a*P q+b*Q q) := by
      intro z Z
      have A := R z Z
      have B := S z Z
      by_cases w : z.src=v
      · rw [ite_eq_left w] at A B
        linear_combination a*A + b*B + h (select Z)
      rw [ite_eq_right w] at A B
      linear_combination a*A+b*B
    exact Classical.byContradiction fun ne => flexible g sub fam (freezes law ne)
  let A := m false*t true - m true*t false
  have nd : A ≠ 0 := by
    intro h
    unfold A at h
    have a := cancel (t true) (-m true) (by
      intro w;cases w
      · linear_combination h
      · ring)
    have b := cancel (t false) (-m false) (by
      intro w;cases w
      · ring
      · linear_combination -h)
    exact nt (by intro i;cases i <;>assumption)
  let B := d false*t true - d true*t false
  let D := m false*d true - m true*d false
  have cr (i : Bool) : A*d i-B*m i-D*t i=0 := by
    unfold A B D;cases i <;>ring
  refine ⟨A,-B,fun q => A*H q-B*P q-D*Q q,nd,?_⟩
  intro z Z
  have a := R z Z
  have b := S z Z
  have c := G z Z
  by_cases w : z.src=v
  · rw [ite_eq_left w] at a b c
    linear_combination A*c-B*a-D*b+cr (select Z)
  rw [ite_eq_right w] at a b c
  linear_combination A*c-B*a-D*b
#print axioms discounted
end Productive.Wide

-- ===== TimeCurve =====
namespace Productive.Wide
open Sesame7Cuts Excursion DoubleCuts Finset
set_option autoImplicit false
set_option maxHeartbeats 4500000
variable {k : ℕ} {M U : Machine (Fin k)} {e f : Fin k}
         {p q : ℕ} {h : ℤ} {l : Log (Fin k)}

/-- Three time polynomials in a single translation family would collinearize
the actual running times, by cancelling in the Laurent domain first. -/
lemma collinear {A B D C₀ C₁ C₂ : LX} {n₀ n₁ n₂ t₀ t₁ t₂ : ℕ}
    (ne : A≠0)
    (P₀ : A*C₀=B+X n₀*D) (P₁ : A*C₁=B+X n₁*D) (P₂ : A*C₂=B+X n₂*D)
    (s₀ : aug C₀=t₀) (s₁ : aug C₁=t₁) (s₂ : aug C₂=t₂) :
    ((t₂:ℤ)-t₀)*((n₁:ℤ)-n₀)=((t₁:ℤ)-t₀)*((n₂:ℤ)-n₀) := by
  have E (n : ℕ) : X n = geo n*(X 1-1)+1 := by rw [geo_m];ring
  have L : (C₂-C₀)*(geo n₁-geo n₀)=(C₁-C₀)*(geo n₂-geo n₀) := by
    apply mul_left_cancel₀ ne
    rw [←mul_assoc,←mul_assoc A (C₁-C₀),mul_sub A C₂,mul_sub A C₁,P₂,P₁,P₀]
    rw [E n₀,E n₁,E n₂]
    ring
  simpa only [map_mul,map_sub,s₀,s₁,s₂,geo_aug] using congrArg aug L

lemma nonlineTime (g : Rules M e f) (fam : Cofinal M U e)
    (A B D : LX) (ne : A≠0)
    (rule : ∀ {p q : ℕ}, 2 ≤ p → 2 ≤ q → ∀ h l, Raise U e p q h l →
       ∃ C : LX, aug C=l.length ∧ A*C=B+X ↑(p+q)*D) : False := by
  obtain ⟨p₀,q₀,hp₀,hq₀,_,h₀,l₀,_,P₀⟩ := fam 2
  obtain ⟨p₁,q₁,hp₁,hq₁,hi,h₁,l₁,_,P₁⟩ := fam (p₀+q₀+1)
  obtain ⟨C₀,t₀,a₀⟩ := rule hp₀ hq₀ h₀ l₀ P₀
  obtain ⟨C₁,t₁,a₁⟩ := rule hp₁ hq₁ h₁ l₁ P₁
  let u := (l₁.length:ℤ)-l₀.length
  let v := (↑(p₁+q₁):ℤ)-↑(p₀+q₀)
  have bad : v=0 := by
    apply noLinear g fam 0 u u (v*l₀.length-u*↑(p₀+q₀))
    intro p q hp hq h l S
    obtain ⟨C,t,W⟩ := rule hp hq h l S
    have R := collinear ne a₀ a₁ W t₀ t₁ t
    unfold u v
    push_cast at *
    linear_combination R
  unfold v at bad
  omega

lemma delta (p q : ℕ) (h : ℤ) :
    changeTape p q h * (X 1-1) =
    (1-X h) + X ((p:ℤ)+1)*(X 1-1) +
      X ↑(p+q) * (X h*(X 5-X 1*(X 1-1)) - X 3) := by
  unfold changeTape
  rw [sub_mul,mul_assoc,sub_mul,sub_mul,geo_m,geo_m]
  rw [show (↑(p+q+5):ℤ) = ↑(p+q)+5 by omega,show (↑(p+q+3):ℤ)=↑(p+q)+3 by omega]
  rw [X_add ↑(p+q) 5,X_add ↑(p+q) 3,X_add ↑(p+q) 1]
  ring

theorem persistent (g : Rules M e f) (fam : Cofinal M U e)
    {a b : LX} {V : Fin k → LX} (law : Law U e a b V) (ne : a≠0)
    (H : ℤ) (F J : LX)
    (key : ∀ {p q : ℕ}, 2 ≤ p → 2 ≤ q → ∀ h l, Raise U e p q h l →
      h=H ∧ X ((p:ℤ)+1) = F+X ↑(p+q)*J) : False := by
  let K := X 1-1
  have kn : K≠0 := by
    unfold K
    exact sub_ne_zero.mpr (by rw [Ne,Xone];decide)
  apply nonlineTime g fam (a*K) ((1-X H)*V e*K-b*(1-X H+F*K))
    (-b*(J*K+X H*(X 5-X 1*K)-X 3)) (mul_ne_zero ne kn)
  intro p q hp hq h l P
  obtain ⟨C,num,spec⟩ := formula law hp hq P
  obtain ⟨rfl,move⟩ := key hp hq h l P
  refine ⟨C,num,?_⟩
  have D := delta p q h
  rw [move] at D
  unfold K
  linear_combination (X 1-1)*spec - b*D
#print axioms nonlineTime
end Productive.Wide

-- ===== Asymmetry =====
namespace Productive.Wide
open Sesame7Cuts Excursion DoubleCuts Finset
set_option autoImplicit false
set_option maxHeartbeats 4600000
variable {k : ℕ} {M U : Machine (Fin k)} {e f v : Fin k}
         {p q : ℕ} {h : ℤ} {l : Log (Fin k)}

def Flat (U : Machine (Fin k)) (e : Fin k) (H J : ℤ) :=
  ∀ {p q : ℕ}, 2 ≤ p → 2 ≤ q → ∀ h l, Raise U e p q h l →
      h=H ∧ jumpIndex p q h=J

lemma flatten (g : Rules M e f) (fam : Cofinal M U e)
    (mono : Mono U e v) (hz : v=e ∨ Fork U e v) :
    ∃ H J : ℤ, Flat U e H J := by
  have ind := familyInd g fam
  obtain ⟨a,b,c,ne,co⟩ := dependent mono hz ind Move
  have z := across g fam co
  subst c
  obtain ⟨V,H⟩ := co
  have law : Glue U e a b V := by simpa only [Glue,sub_zero] using H
  obtain ⟨d,r,w,nd,cost⟩ := dependent mono hz ind (driftCost b V)
  have frame : Cob U e (fun y => a*Move y-b*Ink y-0) := ⟨V,H⟩
  have lock {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) {h l} (path : Raise U e p q h l) :
      a*h=2*b := by linarith only [advanceCharge frame hp hq path]
  have nw : w=0 := by
    apply noLinear g fam 0 (4*d*a+4*d*b) (2*d*a+4*d*b)
      (14*d*a+12*d*b-4*d*V e-2*r)
    intro p q hp hq h l path
    have E := equation law cost hp hq path
    unfold jumpIndex at E
    rw [← E]
    linear_combination 2*d*((p:ℤ)+q+4)*(lock hp hq path)
  subst w
  obtain ⟨p₀,q₀,hp₀,hq₀,_,h₀,l₀,_,P₀⟩ := fam 0
  refine ⟨h₀,jumpIndex p₀ q₀ h₀,?_⟩
  intro p q hp hq h l P
  refine ⟨mul_left_cancel₀ ne ((lock hp hq P).trans (lock hp₀ hq₀ P₀).symm),?_⟩
  apply mul_left_cancel₀ (mul_ne_zero nd (mul_ne_zero (by decide : (2:ℤ)≠0) ne))
  linear_combination (equation law cost hp hq P) - (equation law cost hp₀ hq₀ P₀)

lemma casesFlat (fam : Cofinal M U e) {H J : ℤ} (flat : Flat U e H J) :
    H = -1 ∨ H = -2 := by
  obtain ⟨p,q,hp,hq,hi,h,l,_,P⟩ := fam (J.natAbs+7)
  obtain ⟨rfl,E⟩ := flat hp hq h l P
  unfold jumpIndex at E
  rcases le_or_gt 0 h with r|r
  · have := mul_nonneg r (by omega : (0:ℤ) ≤ p+q+4)
    omega
  by_cases lt : h ≤ -3
  · have := mul_le_mul_of_nonneg_right lt (by omega : (0:ℤ) ≤ p+q+4)
    omega
  omega

theorem obstruction (g : Rules M e f) (sub : Part U M) (fam : Cofinal M U e)
    (mono : Mono U e v) (hz : v=e ∨ Fork U e v) : False := by
  obtain ⟨H,J,flat⟩ := flatten g fam mono hz
  have two := casesFlat fam flat
  have shift : ∃ (p q : ℕ) (h : ℤ) (l : Log (Fin k)), 2 ≤ p ∧ 2 ≤ q ∧
        h≠0 ∧ Raise U e p q h l := by
    obtain ⟨p,q,hp,hq,_,h,l,_,P⟩ := fam 2
    exact ⟨p,q,h,l,hp,hq,by have := (flat hp hq h l P).1;omega,P⟩
  obtain ⟨a,b,W,ne,law⟩ := discounted g sub fam mono hz shift
  rcases two with rfl | rfl
  · apply persistent g fam law ne (-1) (X (J-2)) 0
    intro p q hp hq h l P
    obtain ⟨rfl,E⟩ := flat hp hq h l P
    unfold jumpIndex at E
    rw [mul_zero,add_zero]
    exact ⟨rfl,by congr 1;linarith only [E]⟩
  apply persistent g fam law ne (-2) 0 (X (J+2))
  intro p q hp hq h l P
  obtain ⟨rfl,E⟩ := flat hp hq h l P
  unfold jumpIndex at E
  rw [zero_add,←X_add,Nat.cast_add]
  exact ⟨rfl,by congr 1;linarith only [E]⟩
#print axioms obstruction
end Productive.Wide

-- ===== SingleRun =====
namespace Productive.Wide
open Sesame7Cuts Excursion DoubleCuts Finset
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {σ : Type} {T M : Machine σ} {s : σ} {x y : Point σ} {l : Log σ}

lemma subMask : Part (mask M x l y) M := by
  classical
  rintro a b ⟨w,d,h,r,c⟩
  refine ⟨w,d,?_,r,c⟩
  cases k : a.t a.h <;>simp only [cell,k,mask,Bool.false_eq_true,↓reduceIte] at h ⊢
  · split at h <;>simp_all
  split at h <;>simp_all

variable {k : ℕ} {U V : Machine (Fin k)} {e f : Fin k}
lemma branchFamily (g : Rules U e f) (sub : Part V U) (fam : Cofinal U V e) :
    ∃ i j, i≠j ∧ Fork V e i ∧ Fork V e j := by
  by_contra no
  by_cases some : ∃ j, Fork V e j
  · obtain ⟨j,F⟩ := some
    refine obstruction (v:=j) g sub fam ?_ (.inr F)
    intro u v A B ne same
    by_contra bad
    exact no ⟨u.src,j,ne,⟨u,v,A,B,rfl,same.symm,bad⟩,F⟩
  refine obstruction (v:=e) g sub fam ?_ (.inl rfl)
  intro u v A B _ same
  by_contra bad
  exact some ⟨u.src,u,v,A,B,rfl,same.symm,bad⟩

def Far (U : Machine (Fin k)) (e : Fin k) (N : ℕ) :=
  ∀ p q : ℕ, 2 ≤ p → 2 ≤ q → N ≤ p+q → ∀ h l, Raise U e p q h l →
    ∃ i j : Fin k, i≠j ∧
      Turns U (input e p q) l (absAt (pair e (p+q) 2) h) i ∧
      Turns U (input e p q) l (absAt (pair e (p+q) 2) h) j

theorem eventually (g : Rules U e f) : ∃ B : ℕ, Far U e B := by
  classical
  have per (W : Machine (Fin k)) : ∃ B : ℕ, Part W U → ∀ p q : ℕ, 2 ≤ p → 2 ≤ q →
      B ≤ p+q → ∀ h l, Raise U e p q h l → Raise W e p q h l →
      ∃ i j : Fin k, i≠j ∧ Fork W e i ∧ Fork W e j := by
    by_cases fam : Cofinal U W e
    · exact ⟨0,fun sub _ _ _ _ _ _ _ _ _ => branchFamily g sub fam⟩
    unfold Cofinal at fam
    push Not at fam
    obtain ⟨N,P⟩ := fam
    exact ⟨N,fun _ p q hp hq hi h l A W => (P p q hp hq hi h l A W).elim⟩
  choose bound ack using per
  refine ⟨univ.sup bound,?_⟩
  intro p q hp hq large h l A
  let W := mask U (input e p q) l (absAt (pair e (p+q) 2) h)
  have hi := le_sup (f:=bound) (s:=univ) (mem_univ W)
  obtain ⟨i,j,ne,G,H⟩ := ack W subMask p q hp hq (hi.trans large) h l A (copied A)
  exact ⟨i,j,ne,turn G,turn H⟩

/-- A uniform length threshold for the whole class of k-state machines.
No condition on the ratio of the two input lengths. -/
theorem allTables (k : ℕ) :
    ∃ B, ∀ (U : Machine (Fin k)) (e f : Fin k), Rules U e f → Far U e B := by
  classical
  let D := Machine (Fin k) × Fin k × Fin k
  have per (w : D) : ∃ B, Rules w.1 w.2.1 w.2.2 → Far w.1 w.2.1 B := by
    by_cases g : Rules w.1 w.2.1 w.2.2
    · obtain ⟨a,h⟩ := eventually g
      exact ⟨a,fun _ => h⟩
    exact ⟨0,fun h => (g h).elim⟩
  choose bound ack using per
  refine ⟨univ.sup bound,?_⟩
  intro U e f g p q hp hq large
  have hi := le_sup (f:=bound) (s:=univ) (mem_univ (U,e,f))
  exact ack (U,e,f) g p q hp hq (hi.trans large)
#print axioms eventually
#print axioms allTables
end Productive.Wide

-- ===== Film =====
/- Read signals on an indexed real trajectory, not arbitrary finite words. -/
namespace ClockRank
open Sesame7Cuts Corridor
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {σ τ : Type} {M : Machine σ} {x y : Point σ} {l : Log σ}

structure Film (M : Machine σ) (x : Point σ) (l : Log σ) (y : Point σ) where
  camera : ℕ → Point σ
  first : camera 0=x
  last : camera l.length=y
  frame : ∀ i, ∀ hi : i<l.length,
    Jump M (camera i) (camera (i+1)) ∧ l[i]=ed (camera i) (camera (i+1))

theorem filmed (P : Path M x l y) : Nonempty (Film M x l y) := by
  induction P with
  | nil a => exact ⟨⟨fun _ => a,rfl,rfl,fun _ hi => by simp at hi⟩⟩
  | @more a b c w j _ ih =>
    obtain ⟨B⟩ := ih
    let v : ℕ → Point σ := fun i => match i with
      | 0 => a
      | n+1 => B.camera n
    refine ⟨⟨v,rfl,B.last,?_⟩⟩
    rintro (_|i) hi
    · simp only [v,B.first,List.getElem_cons_zero]
      exact ⟨j,True.intro⟩
    exact B.frame i (Nat.lt_of_succ_lt_succ hi)

variable (B : Film M x l y)
def raw (i : ℕ) := (B.camera i).t (B.camera i).h
def Drives (u : ℕ → Bool) : Prop :=
  ∀ i < l.length, ∀ j < l.length, (B.camera i).q=(B.camera j).q → u i=u j →
    response (B.camera i) (B.camera (i+1)) = response (B.camera j) (B.camera (j+1))

lemma real : Drives B (raw B) := by
  intro i hi j hj
  exact same_action (B.frame i hi).1 (B.frame j hj).1

/- Compare with the response chosen for either fixed read bit at each state. -/
open Classical in
noncomputable def different (policy : σ → Bool) (i : ℕ) : Bool :=
  let c := B.camera i
  let r : Bool → Option (σ × Bool) := fun b => ((if b then (M c.q).2 else (M c.q).1).map
    fun v => (v.2.2,v.2.1))
  if r false=r true then false else decide (raw B i ≠ policy c.q)

open Classical in
lemma admissible (policy : σ → Bool) : Drives B (different B policy) := by
  intro i hi j hj eq c
  by_cases same : raw B i=raw B j
  · exact real B _ hi _ hj eq same
  let R (b : Bool) := (if b then (M (B.camera j).q).2 else (M (B.camera j).q).1).map
       fun v => (v.2.2,v.2.1)
  have u : R false=R true := by
    by_contra t
    simp only [different,eq] at c
    change (if R false=R true then false else decide (raw B i ≠ _)) =
      (if R false=R true then false else decide (raw B j ≠ _)) at c
    rw [ite_eq_right t,ite_eq_right t] at c
    cases bi : raw B i <;>cases bj : raw B j <;>cases p : policy (B.camera j).q <;>
      simp [bi,bj,p] at c same
  obtain ⟨w,d,u₁,e₁,_⟩ := (B.frame i hi).1
  obtain ⟨v,f,u₂,e₂,_⟩ := (B.frame j hj).1
  have U : R (raw B i) = some ((B.camera (i+1)).q,d) := by
    unfold R
    rw [←eq]
    change (cell M (B.camera i)).map _ = _
    rw [u₁];rfl
  have V : R (raw B j) = some ((B.camera (j+1)).q,f) := by
    change (cell M (B.camera j)).map _ = _
    rw [u₂];rfl
  have W : R (raw B i)=R (raw B j) := by cases raw B i <;>cases raw B j <;>simp [u]
  obtain ⟨a,rfl⟩ := Prod.mk.inj (Option.some.inj (U.symm.trans (W.trans V)))
  simp only [response,a,e₁,e₂,add_sub_cancel_left]

lemma travels {i j : ℕ} (le : i ≤ j) (hj : j ≤ l.length) :
    (B.camera i).h - (↑j-(i:ℤ)) ≤ (B.camera j).h ∧
    (B.camera j).h ≤ (B.camera i).h + (↑j-(i:ℤ)) := by
  induction j,le using Nat.le_induction with
  | base => omega
  | succ j _ ih =>
    have := (B.frame j hj).1.adj
    have := ih (by omega)
    omega
#print axioms filmed
end ClockRank

-- ===== CorridorKey =====
namespace ClockRank
open Sesame7Cuts Corridor
set_option autoImplicit false
set_option maxHeartbeats 4000000
variable {σ τ : Type} {M : Machine σ} {x y : Point σ} {l : Log σ}
variable (B : Film M x l y)

def history (u : ℕ → Bool) (d i : ℕ) := fun j : Fin d => u (i-d+j.val)
abbrev Key (σ : Type) (d : ℕ) := σ × (Fin d → Bool)
def head (u : ℕ → Bool) (d i : ℕ) : Loc (Key σ d) :=
  (((B.camera i).q,history u d i),(B.camera i).h)
def feeds {d : ℕ} (u : ℕ → Bool) (i n : ℕ) : Log (Key σ d) :=
  List.ofFn fun j : Fin n =>
    (max (B.camera (i+j.val)).h (B.camera (i+j.val+1)).h, (head B u d (i+j.val+1)).1)

lemma release (u : ℕ → Bool) (d : ℕ) :
    (feeds B (d:=d) u 0 l.length).map (fun z => (z.1,z.2.1)) = l := by
  apply List.ext_getElem
  · simp [feeds]
  intro i _ h
  simpa [feeds,head,ed] using (B.frame i h).2.symm

lemma project (g : τ → σ) (a : ℤ) (w : Log τ) :
    word a (w.map (fun z => (z.1,g z.2))) = (word a w).map g := by
  induction w with
  | nil => rfl
  | cons z w ih =>
    rw [List.map_cons,word_cons,word_cons,ih]
    dsimp
    split <;>rfl

lemma expanded (u : ℕ → Bool) (d : ℕ) (L H : ℤ)
    (D : Driver (Key σ d))
    (matchD : ∀ i < l.length, L ≤ (B.camera i).h → (B.camera i).h < H →
       head B u d (i+1)=move D (head B u d i)) (i n : ℕ) (len : i+n=l.length) :
    Pieces D L H (head B u d i) (feeds B u i n) (head B u d l.length) := by
  induction n generalizing i with
  | zero =>
    rw [Nat.add_zero] at len
    rw [len]
    simpa [feeds] using Pieces.nil (F:=D) (L:=L) (H:=H) (head B u d l.length)
  | succ n ih =>
    have eq : feeds B (d:=d) u i (n+1) =
        (max (B.camera i).h (B.camera (i+1)).h, (head B u d (i+1)).1) ::
        (feeds B u (i+1) n) := by
      unfold feeds
      rw [List.ofFn_succ]
      simp only [Fin.val_zero,Nat.add_zero,Fin.val_succ]
      congr 1
      apply congrArg List.ofFn
      funext j
      rw [show i+(j.val+1)=i+1+j.val by omega]
    rw [eq]
    exact Pieces.push (y:=head B u d (i+1)) (B.frame i (by omega)).1.adj
      (matchD i (by omega)) (ih (i+1) (by omega))

lemma uniform {d i j : ℕ} {u : ℕ → Bool}
    (li : d ≤ i) (lj : d ≤ j)
    (h : history u d i=history u d j) (c : u i = u j) :
    history u d (i+1)=history u d (j+1) := by
  funext a
  unfold history
  by_cases last : a.val+1=d
  · rwa [show i+1-d+a.val=i by omega,show j+1-d+a.val=j by omega]
  have b := congrFun h ⟨a.val+1,by omega⟩
  simpa only [history,show i+1-d+a.val=i-d+(a.val+1) by omega,
    show j+1-d+a.val=j-d+(a.val+1) by omega] using b

lemma factorial (D : Driver τ) [Fintype τ] {a : ℕ} (sz : Fintype.card τ ≤ a) :
    Good D a a.factorial := by
  classical
  intro x
  obtain ⟨i,j,lt,eq⟩ : ∃ i j : Fin (a+1), i<j ∧ (walk D x i.val).1=(walk D x j.val).1 := by
    by_contra bad
    have mono : Function.Injective (fun i : Fin (a+1) => (walk D x i.val).1) := by
      intro i j h
      rcases lt_trichotomy i j with a|a|a
      · exact (bad ⟨i,j,a,h⟩).elim
      · exact a
      exact (bad ⟨j,i,a,h.symm⟩).elim
    have ns := Fintype.card_le_of_injective _ mono
    rw [Fintype.card_fin] at ns
    omega
  let m := j.val-i.val
  let v := walk D x i.val
  let b := (walk D v m).2-v.2
  have up : i.val+m=j.val := by unfold m;omega
  have span := walk_bounds D v m
  refine ⟨i.val,m,by omega,by omega,b,?_,fun ne => Nat.dvd_factorial (by omega) ?_⟩
  · apply Prod.ext
    · rw [←Corridor.add,up]
      exact eq.symm
    simp only [Corridor.shift,b,v]
    omega
  unfold b
  omega
#print axioms expanded
end ClockRank

-- ===== ClockBlock =====
namespace ClockRank
open Sesame7Cuts Corridor
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {σ : Type} {M : Machine σ} {x y : Point σ} {l : Log σ}
variable (B : Film M x l y) (u : ℕ → Bool) (d : ℕ) (L H : ℤ)

def inside (i : ℕ) := i<l.length ∧ L ≤ (B.camera i).h ∧ (B.camera i).h < H

def splitAt (i j : ℕ) :=
  inside B L H i ∧ inside B L H j ∧
  (B.camera i).q=(B.camera j).q ∧ history u d i=history u d j ∧ u i≠u j

def room (x : Point σ) := x.h+d < L ∨ H+d ≤ x.h

lemma margin (front : room d L H x) (rear : room d L H y)
    {i} (a : inside B L H i) : d ≤ i ∧ i+d<l.length := by
  obtain ⟨t,lo,hi⟩ := a
  have lft := travels B (Nat.zero_le i) t.le
  have rgt := travels B t.le le_rfl
  rw [B.first] at lft
  rw [B.last] at rgt
  unfold room at *
  omega

lemma infer (drv : Drives B u) (front : room d L H x) (rear : room d L H y)
    (quiet : ¬∃ i j, splitAt B u d L H i j) :
    ∃ D : Driver (Key σ d), ∀ i < l.length, L ≤ (B.camera i).h → (B.camera i).h < H →
       head B u d (i+1)=move D (head B u d i) := by
  classical
  let val (i : ℕ) := ((head B u d (i+1)).1,(B.camera (i+1)).h-(B.camera i).h)
  have fn (q : Key σ d) : ∃ a : Key σ d × ℤ, (a.2=1 ∨ a.2= -1) ∧
      ∀ i, inside B L H i → (head B u d i).1=q → val i=a := by
    by_cases used : ∃ j, inside B L H j ∧ (head B u d j).1=q
    · obtain ⟨j,r,rfl⟩ := used
      refine ⟨val j,?_,?_⟩
      · have := (B.frame j r.1).1.adj
        unfold val
        dsimp
        omega
      intro i s same
      obtain ⟨a,b⟩ := Prod.mk.inj same
      have c : u i = u j := Classical.byContradiction fun ne =>
        quiet ⟨i,j,s,r,a,b,ne⟩
      obtain ⟨t,v⟩ := Prod.mk.inj (drv i s.1 j r.1 a c)
      have p := uniform (margin B d L H front rear s).1
        (margin B d L H front rear r).1 b c
      exact Prod.ext (Prod.ext t p) v
    exact ⟨(q,1),.inl rfl,fun i e h => (used ⟨i,e,h⟩).elim⟩
  choose res hr un using fn
  refine ⟨⟨fun i => (res i).1,fun i => (res i).2,hr⟩,?_⟩
  intro i hi lo lt
  have eq := un _ i ⟨hi,lo,lt⟩ rfl
  simp only [move,← eq,val]
  refine Prod.ext rfl ?_
  simp only [head]
  omega

variable [Fintype σ]
def size (k d : ℕ) := k*2^d
def step (k d : ℕ) := (size k d).factorial

theorem localConflict (drv : Drives B u) (a : ℤ)
    (front : room d (a-size (Fintype.card σ) d)
      (a+step (Fintype.card σ) d+size (Fintype.card σ) d) x)
    (rear : room d (a-size (Fintype.card σ) d)
      (a+step (Fintype.card σ) d+size (Fintype.card σ) d) y)
    (ne : word a l ≠ word (a+step (Fintype.card σ) d) l) :
    ∃ i j, splitAt B u d (a-size (Fintype.card σ) d)
      (a+step (Fintype.card σ) d+size (Fintype.card σ) d) i j := by
  let n := size (Fintype.card σ) d
  let v := step (Fintype.card σ) d
  by_contra h
  obtain ⟨F,k⟩ := infer B u d _ _ drv front rear h
  let Q := expanded B u d _ _ F k 0 l.length (Nat.zero_add _)
  have count : Fintype.card (Key σ d) = n := by
    simp [Key,n,size,Fintype.card_prod]
  have pos : 0<n := by
    have sw : 0 < Fintype.card σ := Fintype.card_pos_iff.mpr ⟨x.q⟩
    exact Nat.mul_pos sw (by positivity)
  have eq := silent (a:=a) (b:=a+v) (factorial F count.le) pos rfl Q (by
    simp only [head,B.first];unfold room at front
    change x.h < a - size (Fintype.card σ) d ∨
      a+step (Fintype.card σ) d+size (Fintype.card σ) d ≤ x.h
    omega) (by
    simp only [head,B.last];unfold room at rear
    change y.h < a - size (Fintype.card σ) d ∨
      a+step (Fintype.card σ) d+size (Fintype.card σ) d ≤ y.h
    omega)
  apply ne
  have X := project Prod.fst a (feeds B (d:=d) u 0 l.length)
  have Y := project Prod.fst (a+v) (feeds B (d:=d) u 0 l.length)
  rw [release,eq] at X
  rw [release] at Y
  exact X.trans Y.symm
#print axioms localConflict
end ClockRank

-- ===== TemporalRank =====
namespace ClockRank
open Sesame7Cuts
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {σ : Type} {M : Machine σ} {x y : Point σ} {l : Log σ}
         {B : Film M x l y} {d i j : ℕ} {u : ℕ → Bool} {L H : ℤ}

def digit (u : ℕ → Bool) (a : ℕ) : ℚ := if u a then 1 else 0

/-- Subtract two temporal Hankel windows and reverse the columns. -/
def contrast (u : ℕ → Bool) (d i j : ℕ) : Matrix (Fin (d+1)) (Fin (d+1)) ℚ :=
  Matrix.of fun a b =>
    digit u (i-d+a.val+(d-b.val)) - digit u (j-d+a.val+(d-b.val))

lemma cert (eq : history u d i=history u d j) (ne : u i≠u j)
    (li : d ≤ i) (lj : d ≤ j) : (contrast u d i j).rank=d+1 := by
  have tri : (contrast u d i j).IsLowerTriangular := by
    intro a b h
    change a.val < b.val at h
    have z := congrFun eq ⟨a.val+(d-b.val),by omega⟩
    change u (i-d+(a.val+(d-b.val)))=u (j-d+(a.val+(d-b.val))) at z
    simp only [contrast,Matrix.of_apply,digit,Nat.add_assoc,z,sub_self]
  have diag (a : Fin (d+1)) : contrast u d i j a a ≠ 0 := by
    simp only [contrast,Matrix.of_apply,digit,
      show i-d+a.val+(d-a.val)=i by omega,show j-d+a.val+(d-a.val)=j by omega]
    cases a : u i <;> cases b : u j <;>simp [a,b] at ne ⊢
  have nz : (contrast u d i j).det ≠ 0 := by
    rw [Matrix.det_of_isLowerTriangular _ tri]
    exact Finset.prod_ne_zero_iff.mpr (fun a _ => diag a)
  simpa only [Fintype.card_fin] using Matrix.rank_of_det_ne_zero nz

/-- Both 2d+1 windows lie entirely in the enlarged spatial block. -/
def LocalWitness (B : Film M x l y) (u : ℕ → Bool) (d : ℕ) (L H : ℤ) (i j : ℕ) :=
  let valid (n : ℕ) := d ≤ n ∧ n+d<l.length ∧
       ∀ a : ℕ, n-d ≤ a → a ≤ n+d → L ≤ (B.camera a).h ∧ (B.camera a).h < H
  valid i ∧ valid j ∧ (B.camera i).q=(B.camera j).q ∧
    history u d i=history u d j ∧ u i≠u j ∧ (contrast u d i j).rank=d+1

lemma evidence (same : splitAt B u d L H i j) (front : room d L H x) (rear : room d L H y) :
    LocalWitness B u d (L-d) (H+d) i j := by
  have val (n : ℕ) (key : inside B L H n) :
      d ≤ n ∧ n+d<l.length ∧ ∀ a : ℕ, n-d ≤ a → a ≤ n+d →
        L-d ≤ (B.camera a).h ∧ (B.camera a).h < H+d := by
    obtain ⟨lo,hi⟩ := margin B d L H front rear key
    obtain ⟨_,m,a⟩ := key
    refine ⟨lo,hi,?_⟩
    intro w str endw
    rcases le_total w n with t|t
    · have := travels B t (by omega)
      omega
    have := travels B t (by omega)
    omega
  obtain ⟨a,b,c,f,n⟩ := same
  have V := val i a
  have W := val j b
  exact ⟨V,W,c,f,n,cert f n V.1 W.1⟩

/-- An ordinary rank-k factorization of a temporal signal also factors
every such contrast. The state machine need not have such a factorization. -/
theorem factorBound {r : ℕ} (li : d ≤ i) (lj : d ≤ j) (full : (contrast u d i j).rank=d+1)
    (A : ℕ → Fin r → ℚ) (V : Fin r → Fin (d+1) → ℚ)
    (row : ∀ z : ℕ, (i-d ≤ z ∧ z ≤ i ∨ j-d ≤ z ∧ z ≤ j) →
       ∀ b : Fin (d+1), digit u (z+(d-b.val))=∑ a : Fin r, A z a*V a b) :
    d+1 ≤ r := by
  let X : Matrix (Fin (d+1)) (Fin r) ℚ :=
    Matrix.of fun a c => A (i-d+a.val) c - A (j-d+a.val) c
  let Y : Matrix (Fin r) (Fin (d+1)) ℚ := Matrix.of V
  have proof : contrast u d i j=X*Y := by
    ext a b
    simp only [contrast,Matrix.of_apply,Matrix.mul_apply,X,Y,sub_mul,Finset.sum_sub_distrib]
    rw [row (i-d+a.val) (.inl ⟨by omega,by omega⟩),row (j-d+a.val) (.inr ⟨by omega,by omega⟩)]
  rw [proof] at full
  have bound := (Matrix.rank_mul_le_left X Y).trans X.rank_le_card_width
  simpa only [full,Fintype.card_fin] using bound
#print axioms cert
#print axioms factorBound
end ClockRank

-- ===== Peak =====
/-!
A high excursion always distinguishes *every* pair of sufficiently early
times by a later head velocity. This only needs the speed limit, and
applies to every choice of arrival time and net displacement.
-/
namespace ClockRank
open Sesame7Cuts
set_option autoImplicit false
set_option maxHeartbeats 2800000
variable {σ : Type} {M : Machine σ} {x y : Point σ} {l : Log σ}
         (B : Film M x l y) {K d i j : ℕ}

def high (n : ℕ) := ∃ t ≤ l.length,
  x.h + n ≤ (B.camera t).h ∧ y.h + n ≤ (B.camera t).h

lemma height {t n : ℕ} (tl : t ≤ l.length)
    (left : x.h+n ≤ (B.camera t).h) (right : y.h+n ≤ (B.camera t).h) :
    n ≤ t ∧ t+n ≤ l.length := by
  have u := travels B (Nat.zero_le t) tl
  have v := travels B tl le_rfl
  rw [B.first] at u
  rw [B.last] at v
  omega

lemma heightTime {n : ℕ} (up : high B n) : 2*n ≤ l.length := by
  obtain ⟨t,tl,m,h⟩ := up
  have := height B tl m h
  omega

/-- A time pair in the first d+K ticks cannot be translated copies
up to d steps before the end. -/
theorem cannotCopy (up : high B (d+K+1)) (lt : i<j) (early : j ≤ d+K)
    (short : j-i ≤ K)
    (rep : ∀ r, j+r+d ≤ l.length →
      (B.camera (j+r)).h-(B.camera (i+r)).h=(B.camera j).h-(B.camera i).h) : False := by
  classical
  obtain ⟨c,hc,pc,qc⟩ := up
  let test (t : ℕ) := t ≤ l.length ∧ (B.camera c).h ≤ (B.camera t).h
  have middle (t : ℕ) (p : test t) : d+K < t ∧ t+(d+K)<l.length := by
    obtain ⟨top,r⟩ := p
    have := height B top (pc.trans r) (qc.trans r)
    omega
  rcases le_total (B.camera j).h (B.camera i).h with neg | pos
  · have someTime : ∃ t, test t := ⟨c,hc,le_rfl⟩
    let t := Nat.find someTime
    have p : test t := Nat.find_spec someTime
    obtain ⟨lo,hi⟩ := middle t p
    have a := rep (t-j) (by omega)
    rw [show j+(t-j)=t by omega] at a
    apply Nat.find_min someTime (show i+(t-j)<t by omega)
    exact ⟨by omega,p.2.trans (by omega)⟩
  have someTime : ∃ w, w ≤ l.length ∧ test (l.length-w) :=
    ⟨l.length-c,by omega,by rw [show l.length-(l.length-c)=c by omega];exact ⟨hc,le_rfl⟩⟩
  let w := Nat.find someTime
  let t := l.length-w
  have p : w ≤ l.length ∧ test t := Nat.find_spec someTime
  have pw := p.1
  obtain ⟨lo,hi⟩ := middle t p.2
  have a := rep (t-i) (by omega)
  rw [show i+(t-i)=t by omega] at a
  have back : l.length - (j+(t-i)) < w := by unfold t;omega
  apply Nat.find_min someTime back
  refine ⟨by omega,?_⟩
  rw [show l.length-(l.length-(j+(t-i)))=j+(t-i) by omega]
  exact ⟨by omega,p.2.2.trans (by omega)⟩

def velocity (t : ℕ) := (B.camera (t+1)).h-(B.camera t).h

/-- Different early start times have different, aligned future
direction words, witnessed away from both endpoints. -/
theorem distinguish (up : high B (d+K+1)) (di : d ≤ i)
    (lt : i<j) (early : j ≤ d+K) :
    ∃ r : ℕ, j+r+d < l.length ∧ velocity B (i+r) ≠ velocity B (j+r) := by
  by_contra bad
  apply cannotCopy B up lt early (by omega)
  intro r
  induction r with
  | zero => simp
  | succ r ih =>
    intro t
    have z := ih (by omega)
    have vr : velocity B (i+r) = velocity B (j+r) := by
      by_contra ne
      exact bad ⟨r,by omega,ne⟩
    unfold velocity at vr
    rw [← Nat.add_assoc,← Nat.add_assoc i]
    omega
#print axioms cannotCopy
#print axioms distinguish
end ClockRank

-- ===== KeyRank =====
namespace ClockRank
open Sesame7Cuts Corridor
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {σ τ : Type} {M : Machine σ} {x y : Point σ} {l : Log σ}
         (B : Film M x l y) (tag : ℕ → τ) (u : ℕ → Bool) {d i j K : ℕ}

def Generated :=
  ∀ i < l.length, ∀ j < l.length, tag i = tag j → u i = u j →
     tag (i+1)=tag (j+1) ∧ velocity B i=velocity B j

def key (d i : ℕ) := (tag i,history u d i)

def Witness (T d i j : ℕ) :=
   d ≤ i ∧ d ≤ j ∧ i<j ∧ j+d<T ∧ tag i=tag j ∧ history u d i=history u d j ∧
   u i ≠ u j ∧ (contrast u d i j).rank=d+1

theorem forkFromKey (drv : Generated B tag u) (up : high B (d+K+1))
    (di : d ≤ i) (lt : i<j) (early : j ≤ d+K) (same : key tag u d i = key tag u d j) :
    ∃ r, Witness tag u l.length d (i+r) (j+r) := by
  by_contra h
  have stepT (r : ℕ) (hr : j+r+d < l.length)
      (e : key tag u d (i+r) = key tag u d (j+r)) :
      key tag u d (i+r+1)=key tag u d (j+r+1) ∧ velocity B (i+r)=velocity B (j+r) := by
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
    have bit : u (i+r)=u (j+r) := by
      by_contra ne
      exact h ⟨r,by omega,by omega,by omega,hr,e₁,e₂,ne,cert e₂ ne (by omega) (by omega)⟩
    obtain ⟨s,v⟩ := drv _ (by omega) _ (by omega) e₁ bit
    exact ⟨Prod.ext s (uniform (by omega) (by omega) e₂ bit),v⟩
  have all (r : ℕ) (hr : j+r+d ≤ l.length) :
      key tag u d (i+r) = key tag u d (j+r) := by
    induction r with
    | zero => exact same
    | succ r ih => exact (stepT r (by omega) (ih (by omega))).1
  obtain ⟨r,h₁,h₂⟩ := distinguish B up di lt early
  exact h₂ (stepT r h₁ (all r h₁.le)).2

theorem density [Fintype τ] (drv : Generated B tag u) (up : high B (d+K+1))
    (none : ¬∃ i j, Witness tag u l.length d i j) :
    K+1 ≤ Fintype.card τ * 2^d := by
  let F (i : Fin (K+1)) := key tag u d (d+i.val)
  have sep (i j : Fin (K+1)) (lt : i.val<j.val) (e : F i=F j) : False := by
    obtain ⟨r,v⟩ := forkFromKey B tag u drv up (i:=d+i.val) (j:=d+j.val)
      (by omega) (by omega) (by omega) e
    exact none ⟨_,_,v⟩
  have inj : Function.Injective F := by
    intro i j E
    rcases lt_trichotomy i.val j.val with a|a|a
    · exact (sep i j a E).elim
    · exact Fin.ext a
    exact (sep j i a E.symm).elim
  simpa using Fintype.card_le_of_injective F inj

theorem highRank [Fintype τ] (drv : Generated B tag u) (up : high B (d+K+1))
    (small : Fintype.card τ * 2^d ≤ K) :
    ∃ i j, Witness tag u l.length d i j := by
  by_contra none
  have := density B tag u drv up none
  omega

def control (i : ℕ) := (B.camera i).q
def turn (i : ℕ) : Bool := decide (0 < velocity B i)
lemma generated (drv : Drives B u) : Generated B (control B) u :=
  fun i hi j hj same e => Prod.mk.inj (drv i hi j hj same e)

lemma turns : Generated B (fun _ => ()) (turn B) := by
  intro i hi j hj _ e
  refine ⟨rfl,?_⟩
  have v₁ := (B.frame i hi).1.adj
  have v₂ := (B.frame j hj).1.adj
  have a : (0 < velocity B i) ↔ (0 < velocity B j) := by
    rw [← decide_eq_true_eq (p:=0 < velocity B i),← decide_eq_true_eq (p:=0 < velocity B j)]
    exact iff_of_eq (congrArg (· = true) e)
  unfold velocity at a
  unfold velocity
  omega

theorem tapeRank [Fintype σ] (drv : Drives B u)
    (up : high B (d+K+1)) (small : Fintype.card σ*2^d ≤ K) :
    ∃ i j, Witness (control B) u l.length d i j :=
  highRank B _ _ (generated B _ drv) up small

theorem turnRank (up : high B (d+K+1)) (small : 2^d ≤ K) :
    ∃ i j, Witness (fun _ => ()) (turn B) l.length d i j :=
  highRank B _ _ (turns B) up (by simpa using small)
#print axioms forkFromKey
#print axioms density
#print axioms tapeRank
#print axioms turnRank
end ClockRank

-- ===== Fooling =====
/-! A single terminal observable, with *no conjunction of probes*. Its
communication matrix is triangular. The diagonal witnesses are simultaneous
on every cut in a long, common, physically specified interval. -/
namespace MassRank
open Sesame7Cuts Excursion TerminalRank Finset
set_option autoImplicit false
set_option maxHeartbeats 2600000
variable {σ : Type} {M : Machine σ} {s f : σ} {m r A : ℕ} {a : ℤ}
         {P : Fin m → ℕ}
structure Sample (P : Fin m → ℕ) (A r : ℕ) : Prop where
  prime : ∀ i, (P i).Prime
  ordered : StrictMono P
  cap : ∀ i, P i ≤ A
  size : A < r
  base : r.Prime
  gap : ∀ u, r < u → u ≤ r+A → ¬u.Prime

theorem triangle (g : Rules M s f) (b : Sample P A r) (i j : Fin m) :
    accept M s f (P i-1) (P j+r) ↔ i ≤ j := by
  have pi := (b.prime i).two_le
  have pj := (b.prime j).two_le
  have hi := b.cap i
  have hr := b.size
  constructor
  · intro yes
    by_contra! lt
    have e := b.ordered lt
    have no := (upper (p:=P i-1) (N:=P j+r) g (by omega) (by omega)).mp yes
    exact no _ (b.prime j) (by omega) (by rw [show P j+r-P j=r by omega];exact b.base)
  · intro le
    have e := b.ordered.monotone le
    exact Fresh.losing g (by omega : 1 ≤ P i-1) (by omega : P i-1 < P j)
      b.base (fun x h k => b.gap x h (by have := b.cap j;omega))

open Classical in
noncomputable def experiment (M : Machine σ) (s f : σ)
    {m : ℕ} (P : Fin m → ℕ) (r : ℕ) : Matrix (Fin m) (Fin m) ℚ :=
  Matrix.of fun i j => if accept M s f (P i-1) (P j+r) then 1 else 0

theorem fullRank (g : Rules M s f) (b : Sample P A r) :
    (experiment M s f P r).rank = m := by
  have tri : (experiment M s f P r).IsUpperTriangular := by
    intro i j h
    change j < i at h
    simp [experiment,triangle g b,not_le.mpr h]
  have det : (experiment M s f P r).det = 1 := by
    rw [Matrix.det_of_isUpperTriangular tri]
    simp [experiment,triangle g b]
  have h := Matrix.rank_of_det_ne_zero (show (experiment M s f P r).det ≠ 0 by simp [det])
  simpa using h

theorem forced (g : Rules M s f) (b : Sample P A r) (i : Fin m) :
    R M (pair s (P i-1) (r+1)) (out f (P i+r)) := by
  have h := (triangle g b i i).mpr le_rfl
  have := (b.prime i).two_le
  unfold accept at h
  rwa [show P i+r-(P i-1)=r+1 by omega] at h

def RunFamily (M : Machine σ) (s f : σ) (P : Fin m → ℕ) (r : ℕ) (L : Fin m → Log σ) :=
  ∀ i, ∃ y, Path M (input s (P i-1) (r+1)) (L i) y ∧ rel y = out f (P i+r)

theorem existsRuns (g : Rules M s f) (b : Sample P A r) :
    ∃ L, RunFamily M s f P r L := by
  have one (i : Fin m) :
      ∃ l y, Path M (input s (P i-1) (r+1)) l y ∧ rel y = out f (P i+r) := by
    obtain ⟨n,h⟩ := forced g b i
    obtain ⟨l,y,e,_,k⟩ := extract (x:=input s (P i-1) (r+1)) (by simpa [input] using h)
    exact ⟨l,y,e,k⟩
  choose L Y h using one
  exact ⟨L,fun i => ⟨Y i,h i⟩⟩

theorem allCuts (g : Rules M s f) (b : Sample P A r) {L : Fin m → Log σ}
    (runs : RunFamily M s f P r L) (low : (A:ℤ) < a) (hi : a ≤ (r:ℤ)+2) :
    Function.Injective (fun i => word a (L i)) := by
  have L0 (i : Fin m) : 1 ≤ P i-1 := by have := (b.prime i).two_le;omega
  have L1 (i : Fin m) : ((P i-1:ℕ):ℤ)+2 ≤ a := by have := b.cap i;have := L0 i;omega
  have L2 (i : Fin m) : a ≤ ((P i+r:ℕ):ℤ) := by have := (b.prime i).two_le;omega
  have W (i : Fin m) : ticket M s f a (P i-1) (P i+r) (word a (L i)) := by
    obtain ⟨y,h,e⟩ := runs i
    unfold ticket
    rw [show P i+r-(P i-1)=r+1 by have := L0 i;omega]
    exact ⟨_,y,h,e,rfl⟩
  intro i j eq
  change word a (L i) = word a (L j) at eq
  have c := rectangle g (L0 i) (L0 j) (L1 i) (L2 i) (L1 j) (L2 j) (W i)
    (show ticket M s f a (P j-1) (P j+r) (word a (L i)) by rw [eq];exact W j)
  exact le_antisymm ((triangle g b i j).mp c.1) ((triangle g b j i).mp c.2)

theorem arbitrary (g : Rules M s f) (prime : ∀ i, (P i).Prime) (ordered : StrictMono P)
    (cap : ∀ i, P i ≤ A) (width : ℕ) :
    ∃ r ≥ A+width, (experiment M s f P r).rank = m ∧
      (∃ L, RunFamily M s f P r L) ∧ ∀ L, RunFamily M s f P r L →
        ∀ a : ℤ, (A:ℤ) < a → a ≤ (r:ℤ)+2 → Function.Injective (fun i => word a (L i)) := by
  obtain ⟨r,hi,pr,clear⟩ := gap A (A+width+1)
  have b : Sample P A r := ⟨prime,ordered,cap,by omega,pr,clear⟩
  exact ⟨r,by omega,fullRank g b,existsRuns g b,fun L runs a => allCuts g b runs⟩

#print axioms fullRank
#print axioms allCuts
#print axioms arbitrary
end MassRank

-- ===== Resplice =====
/-!
Cycle obstruction across *different* computations.
A relay is witnessed by a finite trajectory on an arbitrary background,
not necessarily a legal input. It transports a right-hand response across
a finite string of fresh ones. A ring would let the same halting experiment
consume arbitrarily many such blocks at linear cost.
-/
namespace TerminalRank
open Sesame7Cuts Excursion DoubleCuts
set_option autoImplicit false
set_option maxHeartbeats 3000000

variable {σ : Type} {M : Machine σ} {s f : σ} {p q d n r m t : ℕ}
         {a b : ℤ} {x y z : Point σ} {l : Log σ} {u v w : List σ}

/-- Input suffix containing r ones, a zero, and q+1 ones. -/
def ray (r q : ℕ) (i : ℤ) :=
  decide (i < (r:ℤ) ∨ (r:ℤ)+1 ≤ i ∧ i ≤ (r:ℤ)+q+1)

/-- A response to the word u, offered by the right half. The left half
is unconstrained. Should the head end on the right, that cell must halt. -/
def Feed (M : Machine σ) (u : List σ) (r q t : ℕ) : Prop :=
  ∃ x y l, Path M x l y ∧ x.h < 0 ∧ (∀ i, 0 ≤ i → x.t i = ray r q i) ∧
    word 0 l = u ∧ (0 ≤ y.h → step M (rel y) = none) ∧ l.length ≤ t

/-- The work added and the number of ones inserted are independent of
the supplied right context. -/
def Link (M : Machine σ) (u v : List σ) : Prop :=
  ∃ d t : ℕ, 0 < d ∧ ∀ r q n, Feed M v r q n → Feed M u (r+d) q (n+t)

theorem linkTrans (h : Link M u v) (g : Link M v w) : Link M u w := by
  obtain ⟨d,t,a,b⟩ := h
  obtain ⟨e,y,c,z⟩ := g
  exact ⟨e+d,y+t,by omega,fun r q n x => by rw [← Nat.add_assoc,← Nat.add_assoc];exact b _ _ _ (z _ _ _ x)⟩

lemma shifted (h : Path M x l y) (lo : x.h < 0)
    (inputOnes : ∀ i : ℤ, 0 ≤ i → i < d → x.t i = true)
    (side : 0 ≤ y.h → (d:ℤ) ≤ y.h)
    (dd : 0 < d) (g : Feed M (word d l) r q t) :
    Feed M (word 0 l) (r+d) q (t+l.length) := by
  obtain ⟨X,Y,L,P,hx,right,E,halt,small⟩ := g
  have ss : synced d x (tr d X) := by unfold synced tr;simp;omega
  have eq : word d l = word d (shift d L) := by
    simpa using ((shift_word d 0 L).trans E).symm
  obtain ⟨sy,S,J,W,sz⟩ := spliceCost (a:=0) (by omega) h (P.translate d) ss eq
  have hl : x.h < (d:ℤ) := by omega
  refine ⟨_,_,_,J,by simpa [join,hl] using lo,?_,W,?_,?_⟩
  · intro i hi
    by_cases b : i < (d:ℤ)
    · simp [join,hl,joinT,b,inputOnes i hi b,ray];omega
    · simp only [join,hl,↓reduceIte,joinT,b,tr,right (i-d) (by omega),ray,decide_eq_decide]
      omega
  · by_cases h1 : y.h < (d:ℤ)
    · simp only [join,h1,↓reduceIte]
      intro bad
      exact (not_le.mpr h1 (side bad)).elim
    · have h2 := mt sy.mpr h1
      have high : 0 ≤ Y.h := by simp [tr] at h2;omega
      have hh := halt high
      rw [← trRel d Y] at hh
      intro _
      simpa [join,h1,rel,step,joinT,h2] using hh
  · simp only [shift,List.length_map] at sz
    omega

theorem interval (h : Path M x l y) (lo : x.h < a) (ab : a < b)
    (inputOnes : ∀ i : ℤ, a ≤ i → i < b → x.t i = true)
    (side : a ≤ y.h → b ≤ y.h) : Link M (word a l) (word b l) := by
  let d := (b-a).toNat
  have dd : 0 < d := by unfold d;omega
  have ed : (d:ℤ)=b + -a := by unfold d;omega
  let L := shift (-a) l
  have link : Link M (word 0 L) (word d L) := by
    refine ⟨d,L.length,dd,fun r q n z => shifted (h.translate (-a)) ?_ ?_ ?_ dd z⟩
    · change x.h + -a < 0;omega
    · intro i hi hj
      exact inputOnes (i- -a) (by omega) (by omega)
    · change 0 ≤ y.h + -a → (d:ℤ) ≤ y.h + -a
      omega
  unfold L at link
  have left : word 0 (shift (-a) l) = word a l := by simpa using shift_word (-a) a l
  rwa [left,ed,shift_word] at link

lemma feed_of_path (p0 : 1 ≤ a) (p1 : a ≤ (p:ℤ)+1)
    (path : Path M (input s p q) l y) (halt : step M (rel y) = none) :
    Feed M (word a l) ((p:ℤ)+1-a).toNat q l.length := by
  refine ⟨_,_,_,path.translate (-a),by simp [tr,input,absAt];omega,?_,?_,
     fun _ => by rw [trRel];exact halt,by simp [shift]⟩
  · intro i hi
    simp only [tr,input,absAt,pair,ray,decide_eq_decide]
    omega
  · simpa using shift_word (-a) a l

lemma connect (p0 : 1 ≤ a) (p1 : a ≤ (p:ℤ)+1)
    (path : Path M (input s p q) l y) (halt : step M (rel y) = none)
    (h : Feed M (word a l) r q t) :
    ∃ z n, run M (pair s (a.toNat+r-1) q) n = some z ∧ step M z = none ∧ n ≤ l.length+t := by
  obtain ⟨X,Y,L,P,hx,right,E,stop,small⟩ := h
  have hi : (input s p q).h < a := by simp only [input,absAt];omega
  have ss : synced a (input s p q) (tr a X) := by unfold synced tr;simp;omega
  have eq : word a l = word a (shift a L) := by
    simpa using ((shift_word a 0 L).trans E).symm
  obtain ⟨sy,S,J,_,sz⟩ := spliceCost (a:=0) (by omega) path (P.translate a) ss eq
  have origin : join a (input s p q) (tr a X) = input s (a.toNat+r-1) q := by
    rw [join,ite_eq_left hi]
    simp only [input,absAt]
    congr 1
    funext i
    by_cases b : i < a
    · simp only [joinT,b,↓reduceIte,pair,decide_eq_decide];omega
    · simp only [joinT,b,↓reduceIte,tr,right (i-a) (by omega),ray,pair,decide_eq_decide];omega
  rw [origin] at J
  refine ⟨_,_,by simpa only [input,rel_abs] using J.relative,?_,?_⟩
  · by_cases h1 : y.h < a
    · simpa [join,h1,rel,step,joinT] using halt
    · have h2 := mt sy.mpr h1
      have high : 0 ≤ Y.h := by simp [tr] at h2;omega
      have hh := stop high
      rw [← trRel a Y] at hh
      simpa [join,h1,rel,step,joinT,h2] using hh
  · simp only [shift,List.length_map] at sz
    omega

theorem noReturn (g : Rules M s f) (hp : 1 ≤ p) (hq : 2 ≤ q)
    (path : Path M (input s p q) l y) (halt : step M (rel y) = none)
    (p0 : 1 ≤ a) (p1 : a ≤ (p:ℤ)+1) : ¬ Link M (word a l) (word a l) := by
  rintro ⟨d,t,dd,more⟩
  let r := ((p:ℤ)+1-a).toNat
  have ha : a.toNat+r=p+1 := by unfold r;omega
  have copies : ∀ i : ℕ, Feed M (word a l) (r+d*i) q (l.length+t*i) := by
    intro i
    induction i with
    | zero => simpa using feed_of_path p0 p1 path halt
    | succ i ih =>
      rw [Nat.mul_succ,Nat.mul_succ t,← Nat.add_assoc,← Nat.add_assoc]
      exact more _ _ _ ih
  let i := t+2*l.length+5
  obtain ⟨z,n,z1,z2,small⟩ := connect p0 p1 path halt (copies i)
  have di : i ≤ d*i := by simpa using Nat.mul_le_mul_right i dd
  rw [show a.toNat+(r+d*i)-1=p+d*i by omega] at z1
  have big := quadratic g (by omega : 1 ≤ p+d*i) hq z1 z2
  have low := Nat.mul_le_mul (by omega : i ≤ p+d*i+1) (by omega : i ≤ p+d*i+2)
  have grow : (2*l.length+5)*1 ≤ (2*l.length+5)*i :=
    Nat.mul_le_mul_left _ (by unfold i;omega)
  rw [Nat.mul_one] at grow
  rw [show i*i = t*i+(2*l.length+5)*i by rw [← Nat.add_mul];congr 1] at low
  omega

/-- The directed graph on transcripts from all halted runs has no
cycle, even if its edges are witnessed by unrelated finite executions. -/
theorem noCycle (g : Rules M s f) (hp : 1 ≤ p) (hq : 2 ≤ q)
    (path : Path M (input s p q) l y) (halt : step M (rel y) = none)
    (p0 : 1 ≤ a) (p1 : a ≤ (p:ℤ)+1) :
    ¬ Relation.TransGen (Link M) (word a l) (word a l) := by
  intro cycle
  have project {u v : List σ} (c : Relation.TransGen (Link M) u v) : Link M u v := by
    induction c with
    | single h => exact h
    | tail _ h ih => exact linkTrans ih h
  exact noReturn g hp hq path halt p0 p1 (project cycle)

#print axioms interval
#print axioms noCycle
end TerminalRank

-- ===== Shorter =====
/-!
The end of a run supplies one terminal side. On the other side even a
proper prefix of the observed crossing sequence allows splicing.
-/
namespace TerminalRank
open Sesame7Cuts Excursion DoubleCuts
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {σ : Type} {M : Machine σ} {s f : σ} {p q d n : ℕ}
         {a b : ℤ} {x y z : Point σ} {l : Log σ} {u : List σ} {side : Bool}

lemma wordPrefix {j : Log σ} (h : j <+: l) (a : ℤ) : (word a j) <+: (word a l) := by
  obtain ⟨v,rfl⟩ := h
  exact ⟨word a v,by simp [word]⟩

lemma truncate (h : Path M x l y) (sub : u <+: word b l) :
    ∃ S z, Path M x S z ∧ word b S = u ∧ S <+: l := by
  induction h generalizing u with
  | nil =>
    obtain ⟨r,er⟩ := sub
    have : u = [] := (List.append_eq_nil_iff.mp er).1
    exact ⟨[],_,.nil _,this.symm,List.prefix_rfl⟩
  | @more x m y l j _ ih =>
    rw [word_cons] at sub
    split at sub
    · rename_i he
      cases u with
      | nil => exact ⟨[],_,.nil _,rfl,List.nil_prefix⟩
      | cons q u =>
        obtain ⟨r,er⟩ := sub
        rw [List.cons_append,List.cons.injEq] at er
        obtain ⟨L,z,H,W,T⟩ := ih (u:=u) ⟨r,er.2⟩
        obtain ⟨D,hd⟩ := T
        refine ⟨_,_,.more j H,by rw [word_cons,ite_eq_left he,W,er.1],D,?_⟩
        rw [List.cons_append,hd]
    · rename_i hn
      obtain ⟨L,z,H,W,T⟩ := ih sub
      obtain ⟨D,hd⟩ := T
      refine ⟨_,_,.more j H,by rw [word_cons,ite_eq_right hn,W],D,?_⟩
      rw [List.cons_append,hd]

lemma settleLeft (h : x.h < b) (halt : step M (rel x) = none) (v : Point σ) :
    step M (rel (join b x v)) = none ∧ (join b x v).h = x.h := by
  exact ⟨by simpa [join,h,rel,step,joinT] using halt,by simp [join,h]⟩
lemma settleRight (same : synced b x y) (h : b ≤ y.h) (halt : step M (rel y) = none) :
    step M (rel (join b x y)) = none ∧ (join b x y).h = y.h := by
  have r := not_lt.mpr h
  have t := mt same.mp r
  exact ⟨by simpa [join,t,r,rel,step,joinT] using halt,by simp [join,t]⟩

theorem stretchEven (bound : band p q side a d) (dd : 0 < d)
    (path : Path M (input s p q) l y) (halt : step M (rel y) = none)
    (lt : y.h < a+d) (w : word (a+d) l <+: word a l) :
    ∀ i : ℕ, ∃ L z, Path M (initial s p q side (d*i)) L z ∧
      step M (rel z) = none ∧ word a L = word a l ∧ L.length ≤ l.length*(i+1) := by
  intro i
  induction i with
  | zero => exact ⟨l,y,by simpa [initial] using path,halt,rfl,by simp⟩
  | succ i ih =>
    obtain ⟨L,z,H,_,W,small⟩ := ih
    have same : synced (a+d) (input s p q) (tr d (initial s p q side (d*i))) := by
      cases side <;> simp only [band,Bool.false_eq_true,↓reduceIte] at bound <;>
        simp only [synced,tr,initial,input,absAt,Bool.false_eq_true,↓reduceIte] <;> omega
    obtain ⟨S,Z,G,U,B⟩ := truncate H (b:=a) (u:=word (a+d) l) (by rw [W];exact w)
    have eq : word (a+d) l = word (a+d) (shift d S) := by rw [shift_word,U]
    obtain ⟨_,t,F,T,len⟩ := spliceCost (a:=a) (by omega) path (G.translate d) same eq
    rw [initial_join bound] at F
    rw [Nat.mul_succ,Nat.add_comm (d*i)]
    refine ⟨t,_,F,(settleLeft lt halt _).1,T,?_⟩
    have := B.length_le
    simp only [shift,List.length_map] at len
    rw [Nat.mul_succ l.length (i+1)]
    omega

theorem stretchOdd (bound : band p q side a d) (dd : 0 < d)
    (path : Path M (input s p q) l y) (halt : step M (rel y) = none)
    (gt : a ≤ y.h) (w : word a l <+: word (a+d) l) :
    ∀ i : ℕ, ∃ L z, Path M (initial s p q side (d*i)) L z ∧
      step M (rel z) = none ∧ word a L <+: word a l ∧ a ≤ z.h ∧ L.length ≤ l.length*(i+1) := by
  intro i
  induction i with
  | zero => exact ⟨l,y,by simpa [initial] using path,halt,List.prefix_rfl,gt,by simp⟩
  | succ i ih =>
    obtain ⟨L,z,H,last,W,Z,small⟩ := ih
    have same : synced (a+d) (input s p q) (tr d (initial s p q side (d*i))) := by
      cases side <;> simp only [band,Bool.false_eq_true,↓reduceIte] at bound <;>
        simp only [synced,tr,initial,input,absAt,Bool.false_eq_true,↓reduceIte] <;> omega
    obtain ⟨S,U,G,V,B⟩ := truncate path (W.trans w)
    have eq : word (a+d) S = word (a+d) (shift d L) := by rw [shift_word,V]
    obtain ⟨sy,t,F,T,len⟩ := spliceCost (a:=a) (by omega) G (H.translate d) same eq
    rw [initial_join bound] at F
    have q0 : a+d ≤ (tr d z).h := by simp [tr,Z]
    obtain ⟨r,head⟩ := settleRight sy q0 (by rw [trRel];exact last)
    rw [Nat.mul_succ,Nat.add_comm (d*i)]
    refine ⟨t,_,F,r,by rw [T];exact wordPrefix B a,by omega,?_⟩
    have := B.length_le
    simp only [shift,List.length_map] at len
    rw [Nat.mul_succ l.length (i+1)]
    omega

theorem directionalPrefix (g : Rules M s f) (hp : 1 ≤ p) (hq : 2 ≤ q)
    (path : Path M (input s p q) l y) (halt : step M (rel y) = none)
    (lo : 1 ≤ a) (gap : a < b) (hi : b ≤ (p:ℤ)+1) :
    (y.h < b → ¬ word b l <+: word a l) ∧
    (a ≤ y.h → ¬ word a l <+: word b l) := by
  let d := (b-a).toNat
  have dd : 0 < d := by unfold d;omega
  have eb : b=a+d := by unfold d;omega
  have bd : band p q true a d := by simp [band,lo];omega
  let i := l.length+1
  have impossible (L : Log σ) (z : Point σ) (H : Path M (initial s p q true (d*i)) L z)
      (last : step M (rel z) = none) (small : L.length ≤ l.length*(i+1)) : False := by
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
  rw [eb]
  constructor
  · intro h E
    obtain ⟨L,z,H,last,_,small⟩ := stretchEven bd dd path halt h E i
    exact impossible L z H last small
  · intro h E
    obtain ⟨L,z,H,last,_,_,small⟩ := stretchOdd bd dd path halt h E i
    exact impossible L z H last small

#print axioms directionalPrefix
end TerminalRank

-- ===== RightWall =====
/-! A necessary arithmetic condition on every repetition within the right
block of a halting computation. If the spacing misses even one prime
threshold, Dirichlet supplies an arbitrarily late forced restart and hence
a quadratic lower bound against the linear cost of splicing. -/
namespace TerminalRank
open Sesame7Cuts Excursion DoubleCuts
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {σ : Type} {M : Machine σ} {s f : σ} {p q d n c : ℕ}
         {a b : ℤ} {x y z : Point σ} {l : Log σ}

def Covers (N p d : ℕ) : Prop :=
  ∀ c : ℕ, c.Prime → c ≤ p → ¬ (N-c).Coprime d

lemma long (g : Rules M s f) (hq : 2 ≤ q) (hc : c.Prime) (lo : c ≤ p)
    (dd : 0 < d) (cop : (p+q-c).Coprime d)
    (all : ∀ i : ℕ, ∃ z t, run M (pair s p (q+d*i)) t = some z ∧
      step M z = none ∧ t ≤ n*(i+1)) : False := by
  obtain ⟨P,hi,pr,eq⟩ := Nat.forall_exists_prime_gt_and_modEq
    (p+q+d*(n+4)) (by omega) cop
  obtain ⟨i,hi'⟩ := eq.symm.dvd'
  have stepprime : (p+(q+d*i)-c).Prime := by
    rw [show p+(q+d*i)-c=P by omega];exact pr
  have e : n+4 < i := by
    by_contra! h
    have := Nat.mul_le_mul_left d h
    omega
  obtain ⟨z,t,run1,last,cost⟩ := all i
  obtain ⟨w,r⟩ := Fresh.winner g hc lo (show 2 ≤ q+d*i by omega) stepprime
  obtain ⟨j,tj,r2⟩ := R.after last run1 r
  have quad := quadratic g (show 1 ≤ p+(q+d*i) by omega) le_rfl r2 last
  have di : i ≤ d*i := by simpa using Nat.mul_le_mul_right i dd
  have low := Nat.mul_le_mul (by omega : n+5 ≤ p+(q+d*i)+1)
    (by omega : i+1 ≤ p+(q+d*i)+2)
  have total := low.trans quad
  rw [Nat.add_mul, Nat.mul_add 5] at total
  omega

theorem wall (g : Rules M s f) (hq : 2 ≤ q)
    (path : Path M (input s p q) l y) (halt : step M (rel y) = none)
    (lo : (p:ℤ)+2 ≤ a) (gap : a < b) (hi : b ≤ (p:ℤ)+q+3)
    (matchW : (y.h < b ∧ word b l <+: word a l) ∨
              (a ≤ y.h ∧ word a l <+: word b l)) :
    Covers (p+q) p (b-a).toNat := by
  let d := (b-a).toNat
  have dd : 0 < d := by unfold d;omega
  have eb : b=a+d := by unfold d;omega
  have bd : band p q false a d := by simp [band,lo];omega
  intro c hc le cop
  apply long (n:=l.length) g hq hc le dd cop
  rw [eb] at matchW
  intro i
  rcases matchW with ⟨less,wp⟩|⟨greater,wp⟩
  · obtain ⟨L,z,H,last,_,bound⟩ := stretchEven bd dd path halt less wp i
    exact ⟨_,_,by simpa only [initial,Bool.false_eq_true,↓reduceIte,input,rel_abs]
      using H.relative,last,bound⟩
  · obtain ⟨L,z,H,last,_,_,bound⟩ := stretchOdd bd dd path halt greater wp i
    exact ⟨_,_,by simpa only [initial,Bool.false_eq_true,↓reduceIte,input,rel_abs]
      using H.relative,last,bound⟩

theorem right (g : Rules M s f) (hq : 2 ≤ q)
    (path : Path M (input s p q) l y) (halt : step M (rel y) = none)
    (lo : (p:ℤ)+2 ≤ a) (gap : a < b) (hi : b ≤ (p:ℤ)+q+3)
    (matchW : word a l = word b l) :
    Covers (p+q) p (b-a).toNat := by
  apply wall g hq path halt lo gap hi
  rw [matchW]
  by_cases le : y.h < b
  · exact .inl ⟨le,List.prefix_rfl⟩
  · exact .inr ⟨by omega,List.prefix_rfl⟩

#print axioms wall
end TerminalRank

-- ===== Wheel =====
/-!
If N is divisible by each prime up to p, the shortest possible repeated
spacing is at least their PRODUCT. This holds for all terminal runs and
both oriented prefix coincidences. The fully forced losing family is
nonempty, e.g. p ≥ 5 and N any positive multiple of primorial p with N > 2p.
-/
namespace TerminalRank
open Sesame7Cuts Excursion DoubleCuts Finset
set_option autoImplicit false
set_option maxHeartbeats 2600000
variable {σ : Type} {M : Machine σ} {s f : σ} {p q d n c N : ℕ}
         {a b : ℤ} {y : Point σ} {l : Log σ}

lemma many_divisors {I : Finset ℕ} {v : ℕ → ℕ}
    (each : ∀ i ∈ I, v i ∣ d)
    (cross : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (v i).Coprime (v j)) :
    (∏ i ∈ I, v i) ∣ d := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
    have h : (v a).Coprime (∏ i ∈ T, v i) :=
      Nat.Coprime.prod_right fun i hi => cross a (mem_insert_self _ _) i
        (mem_insert_of_mem hi) (fun e => ha (e.symm ▸ hi))
    rw [prod_insert ha]
    exact h.mul_dvd_of_dvd_of_dvd (each a (mem_insert_self _ _))
      (ih (fun i hi => each i (mem_insert_of_mem hi))
       (fun i hi j hj => cross i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)))

theorem primorialBound (mult : primorial p ∣ N) (pn : p ≤ N) (dd : 0 < d)
    (covering : Covers N p d) : primorial p ≤ d := by
  let I := (range (p+1)).filter Nat.Prime
  let v : ℕ → ℕ := fun i => (Nat.gcd (N-i) d).minFac
  have info (i : ℕ) (hi : i ∈ I) :
      i ≤ p ∧ (v i).Prime ∧ v i ∣ d ∧ v i ∣ N-i ∧ (v i ≤ p → v i = i) := by
    obtain ⟨le,pr⟩ := mem_filter.mp hi
    have lt := mem_range.mp le
    have prime : (v i).Prime := Nat.minFac_prime (covering i pr (by omega))
    have fac := Nat.minFac_dvd (Nat.gcd (N-i) d)
    have div : v i ∣ N-i := dvd_trans fac (Nat.gcd_dvd_left _ _)
    refine ⟨by omega,prime,dvd_trans fac (Nat.gcd_dvd_right _ _),div,?_⟩
    intro small
    have hiN := dvd_trans (prime.dvd_primorial_iff.mpr small) mult
    exact (Nat.prime_dvd_prime_iff_eq prime pr).mp
      ((Nat.dvd_sub_iff_right (by omega : i ≤ N) hiN).mp div)
  have uniq (i : ℕ) (hi : i ∈ I) (j : ℕ) (hj : j ∈ I) (lt : i < j) : v i ≠ v j := by
    intro eq
    obtain ⟨_,_,_,d1,k1⟩ := info i hi
    obtain ⟨le,_,_,d2,k2⟩ := info j hj
    rw [←eq] at d2
    have diff := Nat.dvd_sub d1 d2
    rw [show N-i-(N-j) = j-i by omega] at diff
    have := Nat.le_of_dvd (by omega : 0 < j-i) diff
    have a := k1 (by omega)
    have b := k2 (by omega)
    omega
  have parts : (∏ i ∈ I, v i) ∣ d := by
    refine many_divisors (fun i hi => (info i hi).2.2.1) ?_
    intro i hi j hj ne
    apply (Nat.coprime_primes (info i hi).2.1 (info j hj).2.1).mpr
    rcases lt_or_gt_of_ne ne with h|h
    · exact uniq i hi j hj h
    · exact Ne.symm (uniq j hj i hi h)
  apply le_trans _ (Nat.le_of_dvd dd parts)
  change (∏ i ∈ I, i) ≤ _
  apply prod_le_prod
  intro i hi
  obtain ⟨le,_,_,_,eq⟩ := info i hi
  by_cases h : v i ≤ p
  · exact (eq h).ge
  · omega

theorem noShort (g : Rules M s f) (hq : 2 ≤ q) (mult : primorial p ∣ p+q)
    (path : Path M (input s p q) l y) (halt : step M (rel y) = none)
    (lo : (p:ℤ)+2 ≤ a) (gap : a < b) (hi : b ≤ (p:ℤ)+q+3)
    (narrow : b-a < (primorial p:ℤ)) :
    (y.h < b → ¬ word b l <+: word a l) ∧
    (a ≤ y.h → ¬ word a l <+: word b l) := by
  have bad (e : (y.h < b ∧ word b l <+: word a l) ∨ (a ≤ y.h ∧ word a l <+: word b l)) :
      False := by
    have cover := wall g hq path halt lo gap hi e
    have := primorialBound mult (by omega) (by omega : 0 < (b-a).toNat) cover
    omega
  exact ⟨fun h w => bad (.inl ⟨h,w⟩),fun h w => bad (.inr ⟨h,w⟩)⟩

theorem uniqueRight (g : Rules M s f) (hq : 2 ≤ q) (mult : primorial p ∣ p+q)
    (path : Path M (input s p q) l y) (halt : step M (rel y) = none)
    (lo : (p:ℤ)+2 ≤ a) (gap : a < b) (hi : b ≤ (p:ℤ)+q+3)
    (narrow : b-a < (primorial p:ℤ)) : word a l ≠ word b l := by
  intro he
  have cover := right g hq path halt lo gap hi he
  have := primorialBound mult (by omega) (by omega : 0 < (b-a).toNat) cover
  omega

theorem forcing (g : Rules M s f) (hp : 1 ≤ p) (lt : p < q) (mult : primorial p ∣ p+q) :
    R M (pair s p q) (out f (p+q)) := by
  apply end_of_no_pair g hp (by omega)
  intro i j le sum win
  have factor := dvd_trans (win.1.dvd_primorial_iff.mpr le) mult
  rw [←sum] at factor
  have ij := (Nat.dvd_add_right (dvd_refl i)).mp factor
  exact Nat.not_prime_of_dvd_of_lt ij win.1.two_le (by omega) win.2

#print axioms primorialBound
#print axioms uniqueRight
#print axioms forcing
end TerminalRank

-- ===== CountCuts =====
/-! This counting argument uses a single ordinary output test at each matrix
entry. The tape behind each crossing is unrestricted. -/
namespace MassRank
open Sesame7Cuts Excursion TerminalRank Finset
set_option autoImplicit false
set_option maxHeartbeats 2200000
variable {σ : Type} {M : Machine σ} {s f : σ} {p q : ℕ} {a : ℤ}
         {x y : Point σ} {l : Log σ}

lemma absent (path : Path M x l y) (lt : x.h < a) (e : word a l = []) :
    word (a+1) l = [] := by
  induction path with
  | nil => rfl
  | @more x z y l j t ih =>
    rw [word_cons] at e
    split at e
    · contradiction
    · rename_i no
      have h := (j.away no).mp lt
      have low : (ed x z).1 ≠ a+1 := by unfold ed;omega
      rw [word_cons,ite_eq_right low,ih h e]

theorem present (g : Rules M s f) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (path : Path M (input s p q) l y) (last : step M (rel y) = none)
    (lo : (p:ℤ)+2 ≤ a) (hi : a ≤ (p:ℤ)+q+2) : word a l ≠ [] := by
  intro eq
  have next := absent path (by simp [input,absAt];omega : (input s p q).h < a) eq
  have cover := right g hq path last lo (by omega : a < a+1) (by omega) (eq.trans next.symm)
  have test := cover 2 Nat.prime_two hp
  rw [show (a+1-a).toNat=1 by omega] at test
  exact test (Nat.coprime_one_right _)

section
variable {k n A r : ℕ} {T : Machine (Fin k)} {e z : Fin k}
    {P : Fin n → ℕ} {L : Fin n → Log (Fin k)}

theorem eachCrosses (g : Rules T e z) (h : Sample P A r)
    (pr : ∀ i, 3 ≤ P i) (runs : RunFamily T e z P r L)
    (low : (A:ℤ) < a) (hi : a ≤ (r:ℤ)+2) (i : Fin n) : word a (L i) ≠ [] := by
  obtain ⟨y,path,last⟩ := runs i
  have ip := pr i
  have cap := h.cap i
  have := h.size
  exact present g (by omega : 2 ≤ P i-1) (by omega : 2 ≤ r+1) path
    (by rw [last];exact g.halt _) (by omega) (by omega)

theorem boundStates (g : Rules T e z) (h : Sample P A r)
    (pr : ∀ i, 3 ≤ P i) (runs : RunFamily T e z P r L)
    (low : (A:ℤ) < a) (hi : a ≤ (r:ℤ)+2)
    (single : ∀ i, (word a (L i)).length ≤ 1) : n ≤ k := by
  have ex (i : Fin n) : ∃ s, word a (L i) = [s] := by
    have h0 := eachCrosses g h pr runs low hi i
    have h1 := single i
    have hn : (word a (L i)).length ≠ 0 := mt List.length_eq_zero_iff.mp h0
    exact List.length_eq_one_iff.mp (by omega)
  choose v w using ex
  have inj : Function.Injective v := by
    intro i j eq
    apply allCuts g h runs low hi
    change word a (L i) = word a (L j)
    rw [w,w,eq]
  simpa using Fintype.card_le_of_injective _ inj

theorem traffic (g : Rules T e z) (h : Sample P A r)
    (pr : ∀ i, 3 ≤ P i) (runs : RunFamily T e z P r L)
    (low : (A:ℤ) < a) (hi : a ≤ (r:ℤ)+2) (D : ℕ) :
    n + (if 0 < D then 1 else 0) ≤
      ((univ : Finset (Fin n)).filter (fun i => D ≤ (word a (L i)).length)).card +
      ∑ j ∈ range D, k^j := by
  classical
  let short := (univ : Finset (Fin n)).filter (fun i => (word a (L i)).length < D)
  let S := short.image fun i => word a (L i)
  have eq : S.card=short.card := card_image_of_injective _ (allCuts g h runs low hi)
  have sub : S ⊆ words k D := by
    intro v hv
    obtain ⟨i,m,rfl⟩ := mem_image.mp hv
    exact words_mem _ (mem_filter.mp m).2
  have part : short.card + ((univ : Finset (Fin n)).filter
      (fun i => D ≤ (word a (L i)).length)).card = n := by
    have t := card_filter_add_card_filter_not (s:=(univ : Finset (Fin n)))
      (fun i => (word a (L i)).length < D)
    simpa [short,not_lt] using t
  have size := words_card k D
  split
  · rename_i pos
    have e : [] ∉ S := by
      intro h'
      obtain ⟨i,_,e⟩ := mem_image.mp h'
      exact eachCrosses g h pr runs low hi i e
    have v : insert [] S ⊆ words k D := insert_subset (words_mem _ pos) sub
    have b := card_le_card v
    rw [card_insert_of_notMem e] at b
    omega
  · have b := card_le_card sub
    omega

end
#print axioms boundStates
#print axioms traffic
end MassRank

-- ===== Nineteen =====
namespace MassRank
open Sesame7Cuts Excursion TerminalRank
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 16000

def P19 (i : Fin 19) : ℕ :=
  ([3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71] : List ℕ).get i

lemma tested : Sample P19 71 31397 := by
  refine ⟨?_,?_,?_,by decide,by norm_num,?_⟩
  · exact of_decide_eq_true (by rfl)
  · have h : ∀ i j, i < j → P19 i < P19 j := by decide
    exact fun _ _ t => h _ _ t
  · decide
  · intro u lo hi
    change u ≤ 31468 at hi
    interval_cases u <;> norm_num

theorem stressTest {k : ℕ} {M : Machine (Fin k)} {s f : Fin k} (g : Rules M s f) :
    (experiment M s f P19 31397).rank = 19 ∧
    (∃ L, RunFamily M s f P19 31397 L) ∧
    ∀ L, RunFamily M s f P19 31397 L → ∀ a : ℤ, 72 ≤ a → a ≤ 31399 →
      Function.Injective (fun i => word a (L i)) ∧
      ((∀ i, (word a (L i)).length ≤ 1) → 19 ≤ k) := by
  have pr : ∀ i, 3 ≤ P19 i := by decide
  exact ⟨fullRank g tested,existsRuns g tested,fun L runs a lo hi =>
    ⟨allCuts g tested runs (by omega : (71:ℤ) < a) hi,
      boundStates g tested pr runs (by omega : (71:ℤ) < a) hi⟩⟩

theorem feedback {M : Machine (Fin 18)} {s f : Fin 18} (g : Rules M s f) :
    ∃ L, RunFamily M s f P19 31397 L ∧
      ∀ a : ℤ, 72 ≤ a → a ≤ 31399 → ∃ i, 2 ≤ (word a (L i)).length := by
  obtain ⟨_,⟨L,runs⟩,any⟩ := stressTest g
  refine ⟨L,runs,fun a lo hi => ?_⟩
  by_contra! no
  have := (any L runs a lo hi).2 (fun i => by have := no i;omega)
  omega

#print axioms stressTest
#print axioms feedback
end MassRank

-- ===== GapAP =====
/-!
The original time bound for a prime left summand on a failed test was
linear. To go further one needs to force simultaneous nonprimality after a
prime hit in the very residue class produced by pumping. Two uses of
Dirichlet suffice, without any prime-tuple hypothesis.
-/
namespace DownRank
open Sesame7Cuts Excursion DoubleCuts PairOrder MassRank Finset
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

/-- If a syntactically valid pair is reached from a losing pair of the
same sum, it cannot have a larger first coordinate. -/
lemma orderLoss (g : Rules M s f) (hp : 1 ≤ p) (hn : p+2 ≤ n)
    (acc : accept M s f p n) (hi : p < i) (top : i+2 ≤ n)
    (e : R M (pair s p (n-p)) (pair s i (n-i))) : False := by
  obtain ⟨m,b⟩ := acc
  obtain ⟨u,k⟩ := e
  obtain ⟨v,_,x⟩ := R.after (g.halt _) b k
  have lose := (upper g (by omega : 1 ≤ i) top).mp ⟨v,x⟩
  obtain ⟨w,z,_⟩ := descent g n p i hp hi.le top (fun j _ hj h => lose j h.1 hj h.2)
  have pos : 0 < u := by
    by_contra! no
    obtain rfl : u=0 := by omega
    have h := congrArg (fun c : Config σ => c.2 ((p:ℤ)+1)) (Option.some.inj k)
    simp only [pair,decide_eq_decide] at h
    omega
  exact noLoop g hp (by omega : 2 ≤ n-p)
    ⟨u+w,by omega,by rw [run_add,k,Option.bind_some,z]⟩

#print axioms gapAP
end DownRank

-- ===== DownZone =====
/-! Pumping at a pair of right-block cuts of one failed update.
There are only four output intervals, even when its absolute head is
otherwise unrestricted. The counting proof will separate them. -/
namespace DownRank
open Sesame7Cuts Excursion DoubleCuts PairOrder MassRank Finset
set_option autoImplicit false
set_option maxHeartbeats 4500000
variable {σ : Type} {M : Machine σ} {s f : σ} {p q d i n : ℕ}
         {a b h : ℤ} {l : Log σ}

def region (p q : ℕ) (h x : ℤ) : ℕ :=
  if x ≤ h then 0 else if x ≤ h+p then 1 else if x ≤ h+p+q+3 then 2 else 3

lemma bounds (p q : ℕ) (h a : ℤ) : region p q h a < 4 := by
  unfold region;split_ifs <;> omega

def increment (u j i : ℕ) := if j=u then i else 0

def tail (s : σ) (p q : ℕ) (h : ℤ) (j n : ℕ) :=
  absAt (pair s (p-1 + increment 1 j n) (q+1 + increment 2 j n))
    (h + (increment 0 j n : ℤ))

lemma stitch (s : σ) (hp : 2 ≤ p) (dd : 0 < d)
    (e : region p q h a = region p q h (a+d)) (n : ℕ) :
    let j := region p q h a
    join (a+d) (decEnd s p q h) (tr d (tail s p q h j n)) =
      tail s p q h j (d+n) := by
  dsimp only
  have four :
      (region p q h a = 0 ∧ a+d ≤ h) ∨
      (region p q h a = 1 ∧ h < a ∧ a+d ≤ h+p) ∨
      (region p q h a = 2 ∧ h+p < a ∧ a+d ≤ h+p+q+3) ∨
      (region p q h a = 3 ∧ h+p+q+3 < a) := by
    unfold region at *
    split_ifs at * <;> omega
  rcases four with ⟨u,ha⟩|⟨u,ha,hb⟩|⟨u,ha,hb⟩|⟨u,ha⟩ <;>
    rw [u] <;> simp [join,tr,decEnd,tail,absAt,increment,show h < a+d ↔ 0 < region p q h a by omega,u] <;>
    (try refine And.intro (by first | rfl | omega) ?_) <;>
    (funext x; unfold joinT; split <;> simp only [pair,decide_eq_decide] <;> omega)

theorem pump (hp : 2 ≤ p) (dd : 0 < d)
    (path : Decr M s p q h l) (bd : band p q false a d)
    (e : region p q h a = region p q h (a+d)) (eq : word a l = word (a+d) l) :
    ∀ i : ℕ, ∃ t,
      Path M (input s p (q+d*i)) t (tail s p q h (region p q h a) (d*i)) ∧
      word a t = word a l ∧ t.length ≤ l.length*(i+1) := by
  intro i
  induction i with
  | zero => exact ⟨l,by simpa [tail,increment,decEnd,Decr] using path,rfl,by simp⟩
  | succ i ih =>
    obtain ⟨L,T,W,c⟩ := ih
    have same : synced (a+d) (input s p q) (tr d (input s p (q+d*i))) := by
      simp [band] at bd
      simp only [synced,input,tr,absAt]
      omega
    have e' : word (a+d) l = word (a+d) (shift d L) := by rw [shift_word,W,eq]
    obtain ⟨_,u,r,y,z⟩ := spliceCost (a:=a) (by omega) path (T.translate d) same e'
    rw [show join (a+d) (input s p q) (tr d (input s p (q+d*i))) = input s p (q+(d+d*i)) from
      initial_join bd s (d*i),stitch s hp dd e] at r
    rw [Nat.mul_succ,Nat.add_comm (d*i)]
    refine ⟨u,r,y,?_⟩
    simp only [shift,List.length_map] at z
    rw [Nat.mul_succ l.length (i+1)]
    omega

end DownRank

-- ===== DownSep =====
/-! A repeated transcript of a failed update is possible only in the
output's *second* block. With prime left input its period is moreover
obstructed arithmetically. There is no bound on the number of visits. -/
namespace DownRank
open Sesame7Cuts Excursion DoubleCuts PairOrder MassRank Finset
set_option autoImplicit false
set_option maxHeartbeats 4500000
variable {σ : Type} {M : Machine σ} {s f : σ} {p q d i n : ℕ}
         {a b h : ℤ} {l : Log σ}

theorem repeatShape (g : Rules M s f) (hp : 2 ≤ p) (hq : 2 ≤ q) (dd : 0 < d)
    (path : Decr M s p q h l) (bd : band p q false a d)
    (e : region p q h a = region p q h (a+d)) (eq : word a l = word (a+d) l) :
    region p q h a = 2 ∧ (p.Prime → ¬q.Coprime d) := by
  let j := region p q h a
  have hit (i : ℕ) : R M (pair s p (q+d*i))
      (pair s (p-1 + increment 1 j (d*i)) (q+1 + increment 2 j (d*i))) := by
    obtain ⟨t,u,_,_⟩ := DownRank.pump hp dd path bd e eq i
    exact ⟨t.length,by simpa only [input,tail,rel_abs,j] using u.relative⟩
  have forced (m : ℕ) (pos : 0 < m) :
      accept M s f p (p+q+stride p q d m) := by
    have r := stretched (side:=false) g hp hq dd (by simp) pos
    unfold accept
    rw [show p+q+stride p q d m-p=q+stride p q d m by omega]
    simpa only [initial,Bool.false_eq_true,↓reduceIte,input,rel_abs] using r
  have j2 : j = 2 := by
    by_contra wrong
    by_cases j1 : j=1
    · let z := stride p q d 1
      have large : 2 ≤ z := by
        have h1 : 0 < d * (p+q).factorial := Nat.mul_pos dd (Nat.factorial_pos _)
        rw [show z=2*(d*(p+q).factorial) by unfold z stride;ring]
        omega
      have w := hit (2*(p+q).factorial*1)
      have r : R M (pair s p (q+z)) (pair s (p-1+z) (q+1)) := by
        simpa [increment,j1,z,stride] using w
      apply orderLoss (i:=p-1+z) g (by omega) (by change p+2 ≤ p+q+z;omega)
          (forced 1 (by decide)) (by omega) (by change p-1+z+2 ≤ p+q+z;omega)
      change R M (pair s p (p+q+z-p)) (pair s (p-1+z) (p+q+z-(p-1+z)))
      rwa [show p+q+z-p=q+z by omega,show p+q+z-(p-1+z)=q+1 by omega]
    have next (m : ℕ) (pos : 0 < m) : R M (pair s (p-1) (q+1)) (out f (p+q+stride p q d m)) := by
      have r : R M (pair s p (q+stride p q d m)) (pair s (p-1) (q+1)) := by
        simpa [increment,wrong,j1,stride] using hit (2*(p+q).factorial*m)
      have u := forced m pos
      unfold accept at u
      rw [show p+q+stride p q d m-p=q+stride p q d m by omega] at u
      obtain ⟨i,b⟩ := r
      obtain ⟨n,v⟩ := u
      obtain ⟨t,_,y⟩ := R.after (g.halt _) v b
      exact ⟨t,y⟩
    have v := out_inj (R.unique (next 1 (by decide)) (next 2 (by decide)) (g.halt _) (g.halt _))
    have pos := stride_pos p q dd (by decide : 0 < 1)
    have dbl : stride p q d 2 = 2 * stride p q d 1 := by unfold stride;ring
    omega
  refine ⟨j2,fun prime co => ?_⟩
  obtain ⟨i,pr,gap⟩ := gapAP p dd co
  apply conflict g prime pr gap
  have v := hit i
  simpa [increment,j2,add_comm,add_left_comm,add_assoc] using v

theorem separate (g : Rules M s f) (hp : p.Prime) (hq : 2 ≤ q)
    (path : Decr M s p q h l) (lo : (p:ℤ)+2 ≤ a) (lt : a < b)
    (hi : b ≤ (p:ℤ)+q+3) (cop : q.Coprime (b-a).toNat)
    (e : region p q h a = region p q h b) : word a l ≠ word b l := by
  let d := (b-a).toNat
  have dd : 0 < d := by unfold d;omega
  have ab : b=a+d := by unfold d;omega
  have bd : band p q false a d := by simp [band];omega
  intro w
  rw [ab] at e w
  exact (repeatShape g hp.two_le hq dd path bd e w).2 hp cop

#print axioms repeatShape
#print axioms separate
end DownRank

-- ===== DownWall =====
namespace DownRank
open Sesame7Cuts Excursion DoubleCuts PairOrder MassRank Finset
set_option autoImplicit false
set_option maxHeartbeats 4500000
variable {σ : Type} {M : Machine σ} {s f : σ} {p q d i n : ℕ}
         {a b h : ℤ} {l : Log σ}

open Directional
variable {k : ℕ} {U : Machine (Fin k)} {e z : Fin k} {r : Log (Fin k)}

theorem visibleAll (g : Rules U e z) (hp : p.Prime) (hq : 2 ≤ q)
    (path : Decr U e p q h r)
    (pos : 1 ≤ a) (hi : a ≤ (p:ℤ)+q+2) : word a r ≠ [] := by
  intro w
  have head : (input e p q).h < a := by simp [input,absAt];omega
  have pf := hp.two_le
  have same (i : ℤ) (ai : a ≤ i) := Directional.untouched path head w ai
  have hz : h = 0 := by
    have hh := same (max h 0+p+q+2) (by omega)
    simp only [input,decEnd,absAt,pair,decide_eq_decide] at hh
    omega
  have rest (b : ℤ) (ab : a ≤ b) : word b r = [] := by
    by_cases eq : a=b
    · rwa [←eq]
    let n := (b-a).toNat
    have t (i : ℕ) : word (a+i) r = [] := by
      induction i with
      | zero => simpa using w
      | succ i ih =>
        rw [Nat.cast_succ,←add_assoc]
        exact MassRank.absent path (by omega) ih
    exact (show a+(n:ℤ)=b by unfold n;omega) ▸ t n
  let b := (p:ℤ)+q+2
  have cop : q.Coprime (b+1-b).toNat := by simp
  have reg : region p q h b = region p q h (b+1) := by
    unfold b region;split_ifs <;> omega
  exact separate g hp hq path (by unfold b;omega) (by omega) (by unfold b;omega)
    cop reg ((rest b hi).trans (rest (b+1) (by unfold b;omega)).symm)

lemma evenAt (path : Decr U e p q h r) (i : ℕ) :
    cost r i % 2 = 0 ↔ h < x i := by
  have pos : (input e p q).h < x i := by simp only [input,absAt,x];omega
  have v := parity path (x i)
  exact ⟨fun a => (v.mp a).mp pos,fun a => v.mpr ⟨fun _ => a,fun _ => pos⟩⟩

/-- Odd crossings force extra steps off the block. -/
lemma charge (path : Decr U e p q h r) (hp : 2 ≤ p)
    (hq : 2 ≤ q) :
    (∑ i ∈ range (p+q+2), cost r i) + 2*movedBy (p+q) h ≤ r.length := by
  by_cases hh : 0 < h
  swap
  · simpa [movedBy,Int.toNat_of_nonpos (by omega : h ≤ 0)] using total (p+q+2) r
  let d := (h - (p:ℤ) - q - 2).toNat
  let u := movedBy (p+q) h
  let top : ℤ := h + (p:ℤ) + q + 2
  have top0 : (input e p q).t top = false := by
    simp only [input,absAt,pair,top,decide_eq_false_iff_not]
    omega
  have top1 : (decEnd e p q h).t top = true := by
    simp only [decEnd,absAt,pair,top,decide_eq_true_eq]
    omega
  have extra (i : ℕ) (hi : i ∈ range u) : 2 ≤ cost r (p+q+2+d+i) := by
    have hl : h < x (p+q+2+d+i) := by unfold d x;omega
    have hr : x (p+q+2+d+i) ≤ top := by
      have hf := mem_range.mp hi
      unfold u movedBy at hf
      unfold top d x
      omega
    have ev := (evenAt path _).mpr hl
    have ne : cost r (p+q+2+d+i) ≠ 0 := by
      intro zero
      have hx : (input e p q).h < x (p+q+2+d+i) := by simp only [input,absAt,x]; omega
      have eq := Directional.untouched path hx (List.length_eq_zero_iff.mp zero) hr
      rw [top0,top1] at eq
      contradiction
    omega
  have ext := sum_le_sum (s := range u) extra
  simp only [sum_const,card_range,smul_eq_mul] at ext
  have all := total (p+q+2+d+u) r
  rw [sum_range_add,sum_range_add] at all
  change (∑ i ∈ range (p+q+2), cost r i) + 2*u ≤ r.length
  rw [mul_comm 2 u]
  omega
end DownRank

-- ===== PeakInput =====
namespace ClockRank
open Sesame7Cuts Excursion DoubleCuts
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {σ : Type} {M : Machine σ} {x y : Point σ} {l : Log σ}
         (B : Film M x l y) {n n' : ℕ}

lemma reduceHigh (up : high B n) (le : n' ≤ n) : high B n' := by
  obtain ⟨t,ht,h₁,h₂⟩ := up
  exact ⟨t,ht,by omega,by omega⟩

lemma seen {a : ℤ} (v : word a l ≠ []) : ∃ t ≤ l.length, a ≤ (B.camera t).h := by
  obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ v
  obtain ⟨w,memW,wz⟩ := List.mem_filterMap.mp hz
  obtain ⟨i,hi,e⟩ := List.getElem_of_mem memW
  rw [←e,(B.frame i hi).2] at wz
  simp only [ed] at wz
  by_cases hm : max (B.camera i).h (B.camera (i+1)).h = a
  · rcases le_total (B.camera i).h (B.camera (i+1)).h with t|t
    · exact ⟨i+1,hi,by omega⟩
    exact ⟨i,hi.le,by omega⟩
  simp [hm] at wz

variable {p q r v : ℕ} {h : ℤ} {k : ℕ} {s : Fin k}
/-- The two endpoints of the computation can be arbitrarily far apart.
The excursion exceeds *both* endpoints by at least p+q+2. -/
lemma farEdge {M : Machine (Fin k)} {l : Log (Fin k)} (P : Path M (input s p q) l (absAt (pair s r v) h))
    (edge : word (p+(q:ℤ)+2) l ≠ []) (big : p+q ≤ r+v)
    (A : Film M (input s p q) l (absAt (pair s r v) h)) : high A (p+q+2) := by
  by_cases hz : h ≤ 0
  · obtain ⟨t,ht,H⟩ := seen A edge
    refine ⟨t,ht,?_,?_⟩ <;>simp only [input,absAt] <;>omega
  let top : ℤ := h+r+v+2
  have vis : word top l ≠ [] := by
    intro bad
    have eq := Directional.untouched P
      (show (input s p q).h < top by simp only [input,absAt,top];omega) bad le_rfl
    simp only [input,pair,absAt,top,decide_eq_decide] at eq
    omega
  obtain ⟨t,ht,H⟩ := seen A vis
  unfold top at H
  refine ⟨t,ht,?_,?_⟩ <;> simp only [input,absAt] <;>omega

variable {U : Machine (Fin k)} {e z : Fin k} {w : Log (Fin k)}

theorem highUp (g : Rules U e z) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (P : Raise U e p q h w)
    (A : Film U (input e p q) w (absAt (pair e (p+q) 2) h)) :
    high A (p+q+2) :=
  farEdge P (visible g hp hq P (by omega) le_rfl) (by omega) A

theorem highDown (g : Rules U e z) (hp : p.Prime) (hq : 2 ≤ q)
    (P : Decr U e p q h w)
    (A : Film U (input e p q) w (decEnd e p q h)) :
    high A (p+q+2) := by
  have := hp.two_le
  exact farEdge P (DownRank.visibleAll g hp hq P (by omega) le_rfl) (by omega) A

#print axioms highUp
#print axioms highDown
end ClockRank

-- ===== Trace =====
/-! An infinite legal continuation cannot become periodic even in its
head velocities. The tape and the internal states need not be periodic. -/
namespace NoRay
open Sesame7Cuts Excursion DoubleCuts ClockRank PairOrder
set_option autoImplicit false
set_option maxHeartbeats 3500000
variable {σ : Type} {M : Machine σ} {x y : Point σ} {l : Log σ}
         {C : ℕ → Point σ} {i t : ℕ}
def Live (M : Machine σ) (C : ℕ → Point σ) := ∀ j, Jump M (C j) (C (j+1))
def speed (C : ℕ → Point σ) (i : ℕ) := (C (i+1)).h-(C i).h

lemma follows (H : Live M C) (i t : ℕ) :
    run M (rel (C i)) t = some (rel (C (i+t))) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run_add,ih,Option.bind_some]
    exact (H _).relative

lemma follow (H : Live M C) {z : Config σ} (A : run M (rel (C i)) t=some z) :
    rel (C (i+t))=z := Option.some.inj ((follows H _ _).symm.trans A)

lemma never (H : Live M C) {z : Config σ} (a : R M (rel (C i)) z)
    (stop : step M z=none) : False := by
  obtain ⟨t,e⟩ := a
  rw [←follow H e,(H _).relative] at stop
  contradiction

lemma alignedView (H : Live M C) (A : Film M x l y)
    (start : rel (C i)=rel x) {j : ℕ} (hj : j ≤ l.length) :
    rel (A.camera j)=rel (C (i+j)) := by
  induction j with
  | zero => rw [A.first,Nat.add_zero,start]
  | succ j ih =>
    have e := (A.frame j hj).1.relative
    rw [ih (by omega),(H _).relative] at e
    exact (Option.some.inj e).symm

lemma movie (H : Live M C) (A : Film M x l y)
    (start : rel (C i)=rel x) {j : ℕ} (hj : j < l.length) :
    velocity A j=speed C (i+j) := by
  have same : cell M (A.camera j)=cell M (C (i+j)) := by
    let read (z : Config σ) := if z.2 0 then (M z.1).2 else (M z.1).1
    simpa only [read,rel,zero_add,cell] using congrArg read (alignedView H A start hj.le)
  obtain ⟨w,b,cmd,u,_⟩ := (A.frame j hj).1
  obtain ⟨w',b',cmd',v,_⟩ := H (i+j)
  rw [cmd,cmd'] at same
  have e : b=b' := congrArg Prod.fst (congrArg Prod.snd (Option.some.inj same))
  simp only [velocity,speed,u,v,e,add_sub_cancel_left]

variable {s f : σ} {p q : ℕ}

lemma next (R0 : Rules M s f) (H : Live M C) (hp : 1 ≤ p) (hq : 2 ≤ q)
    (pos : rel (C i)=pair s p q) :
    ∃ j > i, rel (C j)=pair s (p+q) 2 := by
  rcases nextOrStop R0 hp hq with stop|rise
  · exact (never H (i:=i) (by rw [pos];exact stop) (R0.halt _)).elim
  obtain ⟨w,e⟩ := rise
  have seen : rel (C (i+w)) = pair s (p+q) 2 := follow H (by rwa [pos])
  refine ⟨i+w,?_,seen⟩
  by_contra bad
  rw [show i+w=i by omega,pos] at seen
  have ne := congrArg (fun u : Config σ => u.2 ((p:ℤ)+q+4)) seen
  simp only [pair,decide_eq_decide] at ne
  omega

theorem arbitrarilyLate (R0 : Rules M s f) (H : Live M C)
    (hp : 1 ≤ p) (hq : 2 ≤ q) (a : R M (rel (C 0)) (pair s p q)) (d : ℕ) :
    ∃ j n : ℕ, d ≤ j ∧ d+2 ≤ n ∧ rel (C j)=pair s n 2 := by
  induction d with
  | zero =>
    obtain ⟨v,m⟩ := a
    obtain ⟨j,_,e⟩ := next R0 H hp hq (follow H m)
    exact ⟨j,p+q,Nat.zero_le _,by omega,e⟩
  | succ d ih =>
    obtain ⟨j,n,l,N,r⟩ := ih
    obtain ⟨u,L,z⟩ := next R0 H (by omega : 1 ≤ n) le_rfl r
    exact ⟨u,n+2,by omega,by omega,z⟩

#print axioms movie
#print axioms arbitrarilyLate
end NoRay

-- ===== Infinity =====
namespace NoRay
open Sesame7Cuts Excursion DoubleCuts ClockRank PairOrder
set_option autoImplicit false
set_option maxHeartbeats 4300000
variable {k : ℕ} {M : Machine (Fin k)} {s f : Fin k} {p q : ℕ}
         {C : ℕ → Point (Fin k)}

def Heading (C : ℕ → Point (Fin k)) (j : ℕ) : Bool := decide (0 < speed C j)

/-- The two identical d-bit histories are witnessed arbitrarily late
on a single, infinite trajectory. -/
theorem fullHistory (R0 : Rules M s f) (H : Live M C)
    (hp : 1 ≤ p) (hq : 2 ≤ q) (a : R M (rel (C 0)) (pair s p q))
    (cut d : ℕ) :
    ∃ i j, cut+d ≤ i ∧ i<j ∧ history (Heading C) d i=history (Heading C) d j ∧
      Heading C i≠Heading C j ∧ (contrast (Heading C) d i j).rank=d+1 := by
  obtain ⟨u,leU⟩ : ∃ u : ℕ, 2^d ≤ u := ⟨_,le_rfl⟩
  obtain ⟨v,n,late,big,atV⟩ := arbitrarilyLate R0 H hp hq a (cut+d+u)
  obtain ⟨xv,_,toV⟩ := next R0 H (show 1 ≤ n by omega) le_rfl atV
  have step1 : run M (rel (input s n 2)) (xv-v) = some (pair s (n+2) 2) := by
    rw [show rel (input s n 2)=rel (C v) by simpa only [input,rel_abs] using atV.symm,
      follows H,show v+(xv-v)=xv by omega,toV]
  obtain ⟨l,y,P,_,e⟩ := extract step1
  have rise : Raise M s n 2 y.h l := by
    unfold Raise
    rw [←e,abs_rel]
    exact P
  obtain ⟨A⟩ := filmed rise
  have start : rel (C v)=rel (input s n 2) := by simpa only [input,rel_abs] using atV
  have same (t : ℕ) (lt : t < l.length) : Heading C (v+t)=turn A t := by
    simp only [Heading,turn,movie H A start lt]
  have height := highUp R0 (by omega) le_rfl rise A
  obtain ⟨i,j,lo,lo',lt,en,_,his,ne,_⟩ := turnRank A (d:=d) (K:=u)
    (reduceHigh A height (by omega)) leU
  have hist : history (Heading C) d (v+i) = history (Heading C) d (v+j) := by
    funext u
    unfold history
    rw [show v+i-d+u.val=v+(i-d+u.val) by omega, show v+j-d+u.val=v+(j-d+u.val) by omega,
      same _ (by omega),same _ (by omega)]
    exact congrFun his u
  have hne : Heading C (v+i)≠Heading C (v+j) := by
    rw [same _ (by omega),same _ (by omega)]
    exact ne
  exact ⟨v+i,v+j,by omega,by omega,hist,hne,cert hist hne (by omega) (by omega)⟩

/-- No eventual repeat of the direction stream, for any nonzero period. -/
theorem noRay (R0 : Rules M s f) (H : Live M C)
    (hp : 1 ≤ p) (hq : 2 ≤ q) (a : R M (rel (C 0)) (pair s p q))
    {cut w : ℕ} (pos : 0 < w)
    (periodic : ∀ i ≥ cut, speed C i=speed C (i+w)) : False := by
  obtain ⟨i,j,h,lt,his,ne,_⟩ := fullHistory R0 H hp hq a cut w
  have ei := periodic (i-w) (by omega)
  have ej := periodic (j-w) (by omega)
  rw [Nat.sub_add_cancel (show w ≤ i by omega)] at ei
  rw [Nat.sub_add_cancel (show w ≤ j by omega)] at ej
  have z := congrFun his ⟨0,pos⟩
  apply ne
  simpa only [history,Heading,Nat.add_zero,ei,ej] using z
#print axioms fullHistory
#print axioms noRay
end NoRay

-- ===== Drift =====
namespace NoRay
open Sesame7Cuts
set_option autoImplicit false
set_option maxHeartbeats 3500000

variable {σ : Type} {M : Machine σ} {C : ℕ → Point σ} {i j : ℕ}
         {P : ℤ → Prop} {d : ℤ}

def Follows (M : Machine σ) (C : ℕ → Point σ) :=
  ∀ j, cell M (C j) ≠ none → Jump M (C j) (C (j+1))

def Match (P : ℤ → Prop) (d : ℤ) (x y : Point σ) :=
  x.q=y.q ∧ y.h=x.h+d ∧ ∀ t, P t → x.t t=y.t (t+d)

lemma liftOne (f : Follows M C) (earlier : Jump M (C i) (C (i+1)))
    (loc : P (C i).h) (a : Match P d (C i) (C j)) :
    Jump M (C j) (C (j+1)) ∧ speed C i=speed C j ∧
    Match P d (C (i+1)) (C (j+1)) := by
  obtain ⟨z,b,e,h,t⟩ := earlier
  obtain ⟨q,r,ag⟩ := a
  have eq : cell M (C j) = some (z,b,(C (i+1)).q) := by
    rw [←e]
    simp only [cell,r,ag _ loc,q]
  have u := f j (by simp [eq])
  refine ⟨u,?_⟩
  obtain ⟨z',b',e',h',t'⟩ := u
  obtain ⟨rfl,rfl,nextQ⟩ : z=z' ∧ b=b' ∧ (C (i+1)).q=(C (j+1)).q := by
    simpa using eq.symm.trans e'
  refine ⟨by simp only [speed,h,h',add_sub_cancel_left],nextQ,by omega,?_⟩
  intro w allowed
  simp only [t,t',r,ag _ allowed,add_left_inj]

lemma extend (f : Follows M C) (ij : i<j)
    (alive : ∀ t < j, Jump M (C t) (C (t+1)))
    (closed : ∀ t, P t → P (t+d))
    (loc : ∀ t, i ≤ t → t < j → P (C t).h)
    (a : Match P d (C i) (C j)) (r : ℕ) :
    (∀ t < j+r, Jump M (C t) (C (t+1))) ∧
    (∀ t, i ≤ t → t < j+r → P (C t).h) ∧
    Match P d (C (i+r)) (C (j+r)) := by
  induction r with
  | zero => exact ⟨alive,loc,a⟩
  | succ r ih =>
    obtain ⟨jump,zone,h⟩ := ih
    have now := zone (i+r) (by omega) (by omega)
    obtain ⟨e,_,more⟩ := liftOne f (jump _ (by omega)) now h
    refine ⟨?_,?_,more⟩
    · intro t ht
      rcases lt_or_eq_of_le (show t ≤ j+r by omega) with l|rfl
      · exact jump t l
      exact e
    intro t lo hi
    rcases lt_or_eq_of_le (show t ≤ j+r by omega) with l|rfl
    · exact zone _ lo l
    rw [h.2.1]
    exact closed _ now

variable {k : ℕ} {U : Machine (Fin k)} {s z : Fin k}
         {V : ℕ → Point (Fin k)} {p q : ℕ}

/-- P may be the forward half-line during a unilateral escape or the
whole tape for an exact translated repeat. -/
theorem forbid (g : Rules U s z) (hp : 1 ≤ p) (hq : 2 ≤ q)
    (pair0 : R U (rel (V 0)) (pair s p q)) (f : Follows U V)
    (ij : i<j) (alive : ∀ t < j, Jump U (V t) (V (t+1)))
    (closed : ∀ t, P t → P (t+d))
    (loc : ∀ t, i ≤ t → t < j → P (V t).h)
    (a : Match P d (V i) (V j)) : False := by
  have long := extend f ij alive closed loc a
  have live : Live U V := fun t => (long (t+1)).1 t (by omega)
  apply noRay g live hp hq pair0 (cut:=i) (w:=j-i) (by omega)
  intro t lo
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le lo
  have e := long r
  have step := liftOne f (live (i+r)) (e.2.1 _ (by omega) (by omega)) e.2.2
  rw [show i+r+(j-i)=j+r by omega]
  exact step.2.1

#print axioms forbid
end NoRay

-- ===== Guard =====
namespace NoRay
open Sesame7Cuts
set_option autoImplicit false
set_option maxHeartbeats 3500000
variable {σ : Type} {M : Machine σ} {x y : Point σ} {i j : ℕ}

def advance (M : Machine σ) (x : Point σ) : Point σ :=
  match cell M x with
  | none => x
  | some (w,b,z) => ⟨z,x.h + (if b then 1 else -1), fun u => if u=x.h then w else x.t u⟩

def screen (M : Machine σ) (x : Point σ) : ℕ → Point σ
  | 0 => x
  | j+1 => advance M (screen M x j)

lemma see (M : Machine σ) (x : Point σ) : Follows M (screen M x) := by
  intro t n
  rw [screen,advance]
  cases h : cell M (screen M x t) with
  | none => exact (n h).elim
  | some a =>
    obtain ⟨w,b,q⟩ := a
    exact ⟨w,b,h,rfl,fun _ => rfl⟩

def echo (V : ℕ → Point σ) (i j : ℕ) :=
  (V i).q = (V j).q ∧
  ((∀ t : ℤ, (rel (V i)).2 t = (rel (V j)).2 t) ∨
   ((V i).h < (V j).h ∧
    (∀ t, i ≤ t → t < j → (V i).h ≤ (V t).h) ∧
    ∀ t : ℤ, 0 ≤ t → (rel (V i)).2 t = (rel (V j)).2 t) ∨
   ((V j).h < (V i).h ∧
    (∀ t, i ≤ t → t < j → (V t).h ≤ (V i).h) ∧
    ∀ t : ℤ, t ≤ 0 → (rel (V i)).2 t = (rel (V j)).2 t))

variable {k : ℕ} {U : Machine (Fin k)} {s z : Fin k}
         {V : ℕ → Point (Fin k)} {p q : ℕ}

theorem guard (g : Rules U s z) (hp : 1 ≤ p) (hq : 2 ≤ q)
    (pair0 : R U (rel (V 0)) (pair s p q)) (f : Follows U V)
    (ij : i<j) (alive : ∀ t < j, cell U (V t) ≠ none) : ¬ echo V i j := by
  rintro ⟨state,full|⟨right,zone,eq⟩|⟨left,zone,eq⟩⟩
  · apply forbid (P:=fun _ => True) (d:=(V j).h-(V i).h) g hp hq pair0 f ij
      (fun t ht => f _ (alive t ht)) (fun _ _ => trivial) (fun _ _ _ => trivial)
    refine ⟨state,by omega,?_⟩
    intro t _
    simpa only [rel,sub_add_cancel,show t-(V i).h+(V j).h=t+((V j).h-(V i).h) by omega]
      using full (t-(V i).h)
  · apply forbid (P:=fun v => (V i).h ≤ v) (d:=(V j).h-(V i).h) g hp hq pair0 f ij
      (fun t ht => f _ (alive t ht)) (by intros; omega) zone
    refine ⟨state,by omega,?_⟩
    intro t ht
    simpa only [rel,sub_add_cancel,show t-(V i).h+(V j).h=t+((V j).h-(V i).h) by omega]
      using eq (t-(V i).h) (by omega)
  · apply forbid (P:=fun v => v ≤ (V i).h) (d:=(V j).h-(V i).h) g hp hq pair0 f ij
      (fun t ht => f _ (alive t ht)) (by intros; omega) zone
    refine ⟨state,by omega,?_⟩
    intro t ht
    simpa only [rel,sub_add_cancel,show t-(V i).h+(V j).h=t+((V j).h-(V i).h) by omega]
      using eq (t-(V i).h) (by omega)

def Clear (U : Machine (Fin k)) (x : Point (Fin k)) :=
  ∀ i j, i < j → (∀ t < j, cell U (screen U x t) ≠ none) → ¬echo (screen U x) i j

theorem onLegal (g : Rules U s z) (hp : 1 ≤ p) (hq : 2 ≤ q)
    {x : Point (Fin k)} (pair0 : R U (rel x) (pair s p q)) : Clear U x := by
  intro i j lt alive
  exact guard g hp hq (V:=screen U x) pair0 (see _ _) lt alive

theorem onPair (g : Rules U s z) (hp : 1 ≤ p) (hq : 2 ≤ q) :
    Clear U (Excursion.input s p q) :=
  onLegal g hp hq ⟨0,by change some (rel (absAt _ 0)) = _;rw [rel_abs]⟩
#print axioms onLegal
#print axioms onPair
end NoRay

-- ===== Stamp =====
/-!
Each accessible phase of a position clock must have room for both last
leftward writings as well as a rightward crossing. The labels are only
assumed on actual paths from legal pair inputs. No restriction on the
unreachable part of the state graph.
-/
namespace PhaseSpace
open Sesame7Cuts Excursion Finset
set_option autoImplicit false
set_option maxHeartbeats 3800000

variable {k g : ℕ} {M : Machine (Fin k)} {s f : Fin k} {x y : Point (Fin k)}
         {l : Log (Fin k)} {a : ℤ} {φ : Fin k × Bool → ℤ}

def Labels (M : Machine (Fin k)) (g : ℕ) (φ : Fin k × Bool → ℤ) :=
    ∀ (u : Fin k) (b w r : Bool) (v : Fin k),
      (if b then (M u).2 else (M u).1)=some (w,r,v) →
      ∀ t : Bool, φ (v,t) = (φ (u,b) + (if r then 1 else -1)) % (g:ℤ)

def Stamped (M : Machine (Fin k)) (s : Fin k) (g : ℕ) (φ : Fin k × Bool → ℤ) :=
    φ (s,true)=0 ∧ ∀ (p q : ℕ), 2 ≤ p → 2 ≤ q → ∀ x l, Path M (input s p q) l x →
      φ (x.q,x.t x.h)=x.h % (g:ℤ)

lemma modShift (a b g : ℤ) : (a+b)%g = (a%g+b)%g := by
  rw [Int.add_emod (a%g) b g,Int.emod_emod,←Int.add_emod]

lemma lift (lc : Labels M g φ) (P : Path M x l y)
    (z : φ (x.q,x.t x.h)=x.h%(g:ℤ)) : φ (y.q,y.t y.h)=y.h%(g:ℤ) := by
  induction P with
  | nil => exact z
  | @more u v w l j _ ih =>
    apply ih
    obtain ⟨b,d,e,h,_⟩ := j
    rw [lc _ _ _ _ _ e,z,h,←modShift]

theorem stamps (lc : Labels M g φ) (z : φ (s,true)=0) : Stamped M s g φ := by
  refine ⟨z,?_⟩
  intro p q _ _ x l P
  exact lift lc P (by simp [input,absAt,pair,z])

def Has (M : Machine (Fin k)) (φ : Fin k × Bool → ℤ) (r : ℤ) (w d : Bool) :=
    ∃ (u : Fin k) (b : Bool) (v : Fin k), φ (u,b)=r ∧
      (if b then (M u).2 else (M u).1)=some (w,d,v)

def Aligned (M : Machine (Fin k)) (x : Point (Fin k)) (g : ℕ) (φ : Fin k × Bool → ℤ) :=
   ∀ v l, Path M x l v → φ (v.q,v.t v.h)=v.h%(g:ℤ)

lemma tail (c : Aligned M x g φ) (j : Jump M x y) : Aligned M y g φ :=
  fun _ _ P => c _ _ (.more j P)

/-- Right moves on the way out. -/
lemma outRight (P : Path M x l y) (left : x.h ≤ a) (used : word (a+1) l ≠ [])
    (c : Aligned M x g φ) : ∃ w, Has M φ (a%(g:ℤ)) w true := by
  induction P with
  | nil => simp at used
  | @more x v y l j _ ih =>
    by_cases touch : (ed x v).1=a+1
    · have top := j.over touch
      have p : x.h=a := by omega
      obtain ⟨w,d,e,h,_⟩ := j
      have r : d=true := by
        cases d
        · simp only [Bool.false_eq_true,↓reduceIte] at h
          omega
        · rfl
      subst d
      exact ⟨w,x.q,x.t x.h,v.q,(c _ _ (.nil x)).trans (by rw [p]),e⟩
    rw [word_cons,ite_eq_right touch] at used
    have adj := j.adj
    change max x.h v.h ≠ a+1 at touch
    exact ih (by omega) used (tail c j)

/-- Last exit into the left half. -/
lemma lastLeft (P : Path M x l y) (last : y.h<a) (used : word a l ≠ [])
    (c : Aligned M x g φ) : Has M φ (a%(g:ℤ)) (y.t a) false := by
  induction P with
  | nil => simp at used
  | @more x v y l j rest ih =>
    by_cases more : word a l ≠ []
    · exact ih last more (tail c j)
    have no := not_ne_iff.mp more
    have touch : (ed x v).1=a := by
      by_contra bad
      exact used (by rw [word_cons,ite_eq_right bad,no])
    have par := Directional.parity rest a
    have low : v.h < a := (par.mp (by simp [no])).mpr last
    have top := j.over touch
    have p : x.h=a := by omega
    have same := Directional.untouched rest low no le_rfl
    obtain ⟨w,d,e,h,t⟩ := j
    have val : y.t a=w := by rw [same,t,p,ite_eq_left rfl]
    have r : d=false := by
      cases d
      · rfl
      · simp only [↓reduceIte] at h
        omega
    subst d
    rw [val]
    exact ⟨x.q,x.t x.h,v.q,(c _ _ (.nil x)).trans (by rw [p]),e⟩

#print axioms lastLeft
end PhaseSpace

-- ===== Screen =====
/-! Synchronous comparison of two legal runs. A control split requires
two *live* commands with different (direction,next state). Changing
the write alone, or comparing a live action with a halt, is not a split. -/
namespace Sensitive
open Sesame7Cuts NoRay Excursion
set_option autoImplicit false
set_option maxHeartbeats 3500000

variable {σ : Type} {M : Machine σ} {x y u v : Point σ}
         {D : ℤ → Prop} {i j n : ℕ} {a : Config σ}

def active (M : Machine σ) (x : Point σ) (i : ℕ) :=
  cell M (screen M x i) ≠ none

def untilAt (M : Machine σ) (x : Point σ) (n : ℕ) :=
  ∀ i < n, active M x i

def doneAt (M : Machine σ) (x : Point σ) (n : ℕ) :=
  untilAt M x n ∧ cell M (screen M x n) = none

lemma cut (ok : untilAt M x j) (h : i ≤ j) : untilAt M x i :=
  fun _ le => ok _ (le.trans_le h)

lemma alive (ok : untilAt M x j) (h : i < j) :
    Jump M (screen M x i) (screen M x (i+1)) := see M x i (ok _ h)

lemma actual (ok : untilAt M x n) :
    run M (rel x) n = some (rel (screen M x n)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run_add,ih (cut ok (by omega)),Option.bind_some]
    exact (alive ok (show n<n+1 by omega)).relative

lemma noneCell (M : Machine σ) (x : Point σ) :
    step M (rel x) = none ↔ cell M x = none := by simp [step,rel,cell]

lemma actual' (e : run M (rel x) n=some a) :
    untilAt M x n ∧ rel (screen M x n)=a := by
  induction n generalizing a with
  | zero => exact ⟨fun _ h => (by omega),Option.some.inj e⟩
  | succ n ih =>
    rw [run_add] at e
    cases h : run M (rel x) n with
    | none => simp [h] at e
    | some c =>
      obtain ⟨k,rfl⟩ := ih h
      rw [h,Option.bind_some] at e
      change step M _ = some a at e
      have u : active M x n := by
        intro bad
        have no := (noneCell _ _).mpr bad
        rw [e] at no
        contradiction
      refine ⟨?_,Option.some.inj ((see M x n u).relative.symm.trans e)⟩
      intro i lt
      rcases lt_or_eq_of_le (show i ≤ n by omega) with l|rfl
      · exact k _ l
      exact u

lemma useAt (ok : untilAt M x n) :
    ∃ l, Path M x l (screen M x n) := by
  induction n with
  | zero => exact ⟨[],.nil x⟩
  | succ n ih =>
    obtain ⟨l,P⟩ := ih (cut ok (by omega))
    have append {a b c : Point σ} {l : Log σ} (V : Path M a l b)
        (e : Jump M b c) : ∃ t, Path M a t c := by
      induction V with
      | nil => exact ⟨_,.more e (.nil _)⟩
      | more i _ ih =>
        obtain ⟨_,r⟩ := ih e
        exact ⟨_,.more i r⟩
    exact append P (alive ok (show n<n+1 by omega))

lemma turnOver (stop : doneAt M x n) :
    step M (rel (screen M x n)) = none := (noneCell _ _).mpr stop.2

lemma afterHit (reach : Hit M (rel y) (rel x)) (ok : untilAt M x n) :
    untilAt M y (n+1) := by
  obtain ⟨d,pos,e⟩ := reach
  have t : run M (rel y) (d+n)=some (rel (screen M x n)) := by
    rw [run_add,e,Option.bind_some,actual ok]
  exact cut (actual' t).1 (by omega)

def Mirror (D : ℤ → Prop) (x y : Point σ) :=
  x.q=y.q ∧ x.h=y.h ∧ ∀ i, ¬ D i → x.t i=y.t i

def motion (M : Machine σ) (x : Point σ) := (cell M x).map Prod.snd
def signal (M : Machine σ) (x y : Point σ) (D : ℤ → Prop) :=
  ∃ n : ℕ, untilAt M x (n+1) ∧ untilAt M y (n+1) ∧
    (∀ i ≤ n, Mirror D (screen M x i) (screen M y i)) ∧
    D (screen M x n).h ∧ (screen M x n).t (screen M x n).h ≠
      (screen M y n).t (screen M y n).h ∧
    motion M (screen M x n) ≠ motion M (screen M y n)

lemma readEq (eq : Mirror D x y) (b : x.t x.h=y.t y.h) : cell M x=cell M y := by
  simp only [cell,b,eq.1]

lemma located (eq : Mirror D x y) (b : cell M x ≠ cell M y) :
    D x.h ∧ x.t x.h ≠ y.t y.h := by
  have ne : x.t x.h ≠ y.t y.h := fun h => b (readEq eq h)
  exact ⟨Classical.byContradiction (fun d => ne ((eq.2.2 _ d).trans (by rw [eq.2.1]))),ne⟩

lemma mirrorStep (eq : Mirror D x y) (a : Jump M x u) (b : Jump M y v)
    (same : motion M x=motion M y) : Mirror D u v := by
  obtain ⟨w,d,g,h,t⟩ := a
  obtain ⟨w',d',g',h',t'⟩ := b
  have ctrl : (d,u.q)=(d',v.q) := by simpa only [motion,g,g',Option.map_some,
    Option.some.injEq] using same
  obtain ⟨rfl,next⟩ := Prod.mk.inj ctrl
  refine ⟨next,by rw [h,h',eq.2.1],?_⟩
  intro i outside
  rw [t,t',←eq.2.1]
  by_cases hit : i=x.h
  · have cmp := readEq (M:=M) eq (by rw [←eq.2.1,←hit];exact eq.2.2 _ outside)
    rw [g,g'] at cmp
    rw [show w=w' from (Prod.mk.inj (Option.some.inj cmp)).1,ite_eq_left hit,ite_eq_left hit]
  rw [ite_eq_right hit,ite_eq_right hit]
  exact eq.2.2 _ outside

lemma coupled (start : Mirror D x y) (no : ¬signal M x y D)
    (a : untilAt M x n) (b : untilAt M y n) :
    ∀ i ≤ n, Mirror D (screen M x i) (screen M y i) := by
  induction n with
  | zero =>
    intro i le
    rw [show i=0 by omega]
    exact start
  | succ n ih =>
    have h := ih (cut a (by omega)) (cut b (by omega))
    intro i le
    rcases lt_or_eq_of_le le with l|rfl
    · exact h i (by omega)
    have now := h n le_rfl
    apply mirrorStep now (alive a (by omega)) (alive b (by omega))
    by_contra diff
    obtain ⟨loc,bits⟩ := located now (M:=M) (fun e => diff (by simp [motion,e]))
    exact no ⟨n,a,b,h,loc,bits,diff⟩

#print axioms coupled
end Sensitive

-- ===== Tiny =====
/-! Executable partial-table search. A tape is stored as two natural
numbers, with the scanned cell at the low bit of the right half. -/
namespace SmallRun
open Sesame7Cuts NoRay Sensitive
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 4000

abbrev Table := ℕ → ℕ

structure View where
  q : ℕ
  l : ℕ
  r : ℕ
  h : ℤ

def slot (x : View) := 2*x.q+x.r%2

def sendR (v : ℕ) := (v/2%2==1)
def go (x : View) (v : ℕ) : View :=
  if sendR v then ⟨v/4,2*x.l+v%2,x.r/2,x.h+1⟩
  else ⟨v/4,x.l/2,4*(x.r/2)+2*(v%2)+x.l%2,x.h-1⟩

def revise (A : Table) (i v : ℕ) : Table := fun j => if i==j then v else A j
def seed (k : ℕ) : Table := fun j => if j==2 then 4*k else 4*k+1

/-- Includes equality of the entire relative tape, and one-sided escape. -/
def trap (a b : View) (lo hi : ℤ) : Bool :=
  (a.q==b.q) && (((a.l==b.l) && (a.r==b.r)) ||
    (decide (a.h < b.h) && decide (a.h ≤ lo) && (a.r==b.r)) ||
    (decide (b.h < a.h) && decide (hi ≤ a.h) && (a.l==b.l) && (a.r%2==b.r%2)))

def flagged (b : View) : List View → ℤ → ℤ → Bool
 | [],_,_ => false
 | a::l, lo, hi => trap a b lo hi || flagged b l (min lo a.h) (max hi a.h)

def every : ℕ → (ℕ → Bool) → Bool
 | 0,_ => true
 | n+1,p => p n && every n p

/-- One candidate incoming transition, including its written symbol. -/
def prior (A : Table) (x : View) (i : ℕ) (test : View → Bool) : Bool :=
  let v := A i
  if v/4==x.q then
    if sendR v then (v%2==x.l%2) && test ⟨i/2,x.l/2,2*x.r+i%2,x.h-1⟩
    else (v%2==(x.r/2)%2) && test ⟨i/2,2*x.l+x.r%2,2*(x.r/4)+i%2,x.h+1⟩
  else false

/-- The reverse search allows stopping at any state with the source tape. -/
def back (k : ℕ) (A : Table) (L R : ℕ) : ℕ → View → Bool
  | 0,_ => true
  | d+1,x =>
    ((x.l==L) && (x.r==R)) || !(every (2*k) (fun i => !(prior A x i (back k A L R d))))

def finish (k : ℕ) : ℕ → Table → Bool
  | 0,A => !(back k A 0 59 7 ⟨1,1,14,0⟩)
  | n+1,A =>
    if 4*k < A n then every (4*k) (fun v => finish k n (revise A n v))
    else finish k n A

def close (k : ℕ) : ℕ → Table → View → List View → Bool
  | 0,A,x,hist => flagged x hist x.h x.h || finish k (2*k) A
  | d+1,A,x,hist =>
    flagged x hist x.h x.h ||
    (let j := slot x
     let v := A j
     if v < 4*k then close k d A (go x v) (x::hist)
     else if v==4*k then true
     else every (4*k) (fun w => close k d (revise A j w) (go x w) (x::hist)))

def check (k n : ℕ) := close k n (seed k) ⟨0,0,0,0⟩ []
end SmallRun

-- ===== Slices =====
namespace SmallRun
open Sesame7Cuts NoRay Sensitive
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 4000

variable {A U : Table} {k i j v n d : ℕ} {x : View}

lemma each {p : ℕ → Bool} (H : every n p=true) (t : i<n) : p i=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [every,Bool.and_eq_true] at H
    by_cases h : i=n
    · exact h.symm ▸ H.1
    exact ih H.2 (by omega)

lemma member {p : ℕ → Bool} (t : i<n) (h : p i=true) :
    (!every n (fun j => !(p j)))=true := by
  by_contra! bad
  have y : every n (fun j => !(p j))=true := by simpa using bad
  have r := each y t
  simp [h] at r

/-- The same total table supplies a witness in each branch along
its own first-use order. The only forced halt is slot 2. -/
def agrees (k : ℕ) (U A : Table) := ∀ i, A i ≤ 4*k → U i=A i

lemma patch (h : agrees k U A) (i : ℕ) : agrees k U (revise A i (U i)) := by
  intro j le
  by_cases eq : i=j
  · subst j;simp [revise]
  simp only [revise,beq_iff_eq,eq,↓reduceIte] at le ⊢
  exact h j le

def passes (k : ℕ) (U : Table) :=
  ∀ A : Table, (∀ i < 2*k, U i=A i) → back k A 0 59 7 ⟨1,1,14,0⟩=true

lemma survive (ok : ∀ i, i≠2 → U i<4*k) (endp : passes k U)
    (co : agrees k U A) (f : A 2=4*k)
    (seen : ∀ i, n ≤ i → i<2*k → A i ≤ 4*k) : finish k n A ≠ true := by
  induction n generalizing A with
  | zero =>
    have e := endp A (fun i hi => co i (seen i (by omega) hi))
    simp [finish,e]
  | succ n ih =>
    rw [finish]
    split
    next bigger =>
      have ne : n≠2 := by rintro rfl;omega
      intro b
      apply ih (patch co n) (by simp [revise,ne,f]) _ (each b (ok n ne))
      intro i hi l
      by_cases h : n=i
      · subst i;simpa [revise] using (ok n ne).le
      simp only [revise,beq_iff_eq,h,↓reduceIte]
      exact seen i (by omega) l
    next small =>
      apply ih co f
      intro i hi l
      by_cases h : n=i
      · subst i;omega
      exact seen i (by omega) l

def history (V : ℕ → View) : ℕ → List View
  | 0 => []
  | n+1 => V n :: history V n

structure Launch (k : ℕ) (U : Table) (V : ℕ → View) (n : ℕ) : Prop where
  init : V 0=⟨0,0,0,0⟩
  free : ∀ i ≤ n, flagged (V i) (history V i) (V i).h (V i).h = false
  live : ∀ i < n, U (slot (V i)) < 4*k
  step : ∀ i < n, V (i+1) = go (V i) (U (slot (V i)))

lemma coversAll {V : ℕ → View} (H : Launch k U V n) (ok : ∀ i, i≠2 → U i<4*k)
    (stop : U 2=4*k) (endp : passes k U)
    (co : agrees k U A) (f : A 2=4*k) (lim : i+d=n) :
    close k d A (V i) (history V i) ≠ true := by
  induction d generalizing i A with
  | zero =>
    rw [close,H.free i (by omega),Bool.false_or]
    exact survive ok endp co f (fun _ _ _ => by omega)
  | succ d ih =>
    have r : i<n := by omega
    have act := H.live i r
    have go' := H.step i r
    rw [close,H.free i r.le,Bool.false_or]
    dsimp only
    by_cases h : A (slot (V i)) < 4*k
    · rw [ite_eq_left h,←co _ h.le,←go']
      exact ih co f (i:=i+1) (by omega)
    rw [ite_eq_right h]
    have ne : A (slot (V i))≠4*k := by
      intro eq
      have e := co _ eq.le
      omega
    rw [ite_eq_right (show ¬ (A (slot (V i)) == 4*k)=true by simpa)]
    intro b
    have x := each b act
    rw [←go'] at x
    have e : slot (V i)≠2 := by intro eq;rw [eq,stop] at act;omega
    exact ih (patch co _) (by simp [revise,e,f]) (i:=i+1) (by omega) x

theorem aliveSearch {V : ℕ → View} (H : Launch k U V n) (ok : ∀ i, i≠2 → U i<4*k)
    (stop : U 2=4*k) (endp : passes k U) : check k n ≠ true := by
  have co : agrees k U (seed k) := by
    intro i hi
    by_cases h : i=2
    · subst i;simp [seed,stop]
    simp [seed,h] at hi
  rw [check,←H.init]
  exact coversAll H ok stop endp co (by simp [seed]) (show 0+n=n by omega)

#print axioms aliveSearch
end SmallRun

-- ===== Rewind =====
namespace SmallRun
open Sesame7Cuts NoRay Sensitive
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 4000

variable {A U : Table} {k i n L R : ℕ} {x : View}

/-- All forward paths out of the source pattern. -/
inductive Reach (k : ℕ) (U : Table) (L R : ℕ) : View → Prop where
  | start (q : ℕ) (h : ℤ) : Reach k U L R ⟨q,L,R,h⟩
  | more {x : View} : Reach k U L R x → slot x < 2*k →
      Reach k U L R (go x (U (slot x)))

lemma rewind (p : View → Bool) (z : ℤ) (ok : ∀ h, p {x with h:=h}=true)
    (eq : A (slot x)=U (slot x)) :
    prior A {go x (U (slot x)) with h:=z} (slot x) p=true := by
  generalize U (slot x) = v at *
  have hq : slot x / 2=x.q := by unfold slot;omega
  have hr : slot x % 2=x.r%2 := by unfold slot;omega
  by_cases e : sendR v=true
  · have u : (2*x.l+v%2)%2=v%2 := by omega
    have l : (2*x.l+v%2)/2=x.l := by omega
    have r : 2*(x.r/2)+x.r%2=x.r := by omega
    simp only [prior,eq,go,e,↓reduceIte,hq,hr,u,l,r,beq_self_eq_true,Bool.true_and]
    exact ok _
  have u : (4*(x.r/2)+2*(v%2)+x.l%2)/2%2=v%2 := by omega
  have l : 2*(x.l/2)+(4*(x.r/2)+2*(v%2)+x.l%2)%2=x.l := by omega
  have r : 2*((4*(x.r/2)+2*(v%2)+x.l%2)/4)+x.r%2=x.r := by omega
  simp only [prior,eq,go,e,Bool.false_eq_true,↓reduceIte,hq,hr,u,l,r,beq_self_eq_true,Bool.true_and]
  exact ok _

lemma reverse (eq : ∀ i < 2*k, U i=A i) (P : Reach k U L R x)
    (d : ℕ) (z : ℤ) : back k A L R d {x with h:=z}=true := by
  induction P generalizing d z with
  | start q h => cases d <;>simp [back]
  | @more x _ hi ih =>
    cases d with
    | zero => rfl
    | succ d =>
      rw [back,Bool.or_eq_true]
      right
      apply member hi
      exact rewind (back k A L R d) z (ih d) (eq _ hi).symm

theorem lastSeven {h : ℤ} (P : Reach k U 0 59 ⟨1,1,14,h⟩) : passes k U :=
  fun _ eq => reverse eq P 7 0

#print axioms lastSeven
end SmallRun

-- ===== Keying =====
namespace SmallRun
open Sesame7Cuts NoRay Sensitive
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 4000

variable {σ : Type} {k n : ℕ} {U : Table} {M : Machine σ} {Q : σ → ℕ}
         {x y : Point σ} {u v : View} {z : σ}

def num (Q : σ → ℕ) (b r : Bool) (z : σ) := 4*Q z+2*r.toNat+b.toNat

structure Keyed (M : Machine σ) (Q : σ → ℕ) (k : ℕ) (U : Table) : Prop where
  uniq : Function.Injective Q
  bound : ∀ z, Q z<k
  stop : U 2=4*k
  ok : ∀ i, i≠2 → U i<4*k
  slotEq : ∀ z (bit b r : Bool) q, (if bit then (M z).2 else (M z).1)=some (b,r,q) →
    U (2*Q z+Bool.toNat bit)=num Q b r q

lemma numLe (B : ∀ z, Q z<k) (b r : Bool) (z : σ) : num Q b r z < 4*k := by
  have := B z
  cases b <;> cases r <;> simp only [num,Bool.toNat_true,Bool.toNat_false] <;>omega

theorem fill (inj : Function.Injective Q) (B : ∀ z, Q z<k) (f : σ)
    (one : Q f=1) (halt : (M f).1=none) : ∃ U, Keyed M Q k U := by
  classical
  let Is (i w : ℕ) := ∃ (z : σ) (a b r : Bool) (u : σ),
    2*Q z+a.toNat=i ∧ (if a then (M z).2 else (M z).1)=some (b,r,u) ∧ num Q b r u=w
  have lower := B f
  have none : ∀ w, ¬ Is 2 w := by
    rintro w ⟨x,a,b,r,u,e,h,_⟩
    cases a
    · have eq : x=f := inj (by simp at e;omega)
      simp [eq,halt] at h
    · simp at e
  have unique {i w v : ℕ} (a : Is i w) (b : Is i v) : w=v := by
    obtain ⟨x,l,_,_,_,e,h,rfl⟩ := a
    obtain ⟨y,r,_,_,_,e',h',rfl⟩ := b
    have t : l=r ∧ Q x=Q y := by
      cases l <;> cases r <;>simp at e e' ⊢ <;>omega
    rw [t.1,inj t.2,h'] at h
    simpa using congrArg (fun u : Option (Bool × Bool × σ) => u.map (fun v => num Q v.1 v.2.1 v.2.2)) h.symm
  let A (i : ℕ) := if i=2 then 4*k else if e : ∃ w, Is i w then e.choose else 0
  refine ⟨A,inj,B,by simp [A],?_,?_⟩
  · intro i ne
    unfold A
    rw [ite_eq_right ne]
    split
    next e =>
      obtain ⟨x,a,b,r,w,_,_,eq⟩ := e.choose_spec
      rw [←eq];exact numLe B _ _ _
    omega
  intro x a b r w h
  have u : Is (2*Q x+a.toNat) (num Q b r w) := ⟨x,a,b,r,w,rfl,h,rfl⟩
  have e : ∃ v, Is (2*Q x+a.toNat) v := ⟨_,u⟩
  have ne : 2*Q x+a.toNat≠2 := by intro eq;rw [eq] at u;exact none _ u
  unfold A
  rw [ite_eq_right ne,dite_eq_left e]
  exact unique e.choose_spec u

/-- State numbers can be chosen independently of the pair entry. -/
lemma threeLabels {m : ℕ} (hm : m ≤ 3) (e f : Fin m) (ef : e≠f) :
    ∃ Q : Fin m → ℕ, Function.Injective Q ∧ (∀ z, Q z<3) ∧ Q e=0 ∧ Q f=1 := by
  let Q := fun j : Fin m => if j=e then 0 else if j=f then 1 else 2
  refine ⟨Q,?_,?_,by simp [Q],by simp [Q,Ne.symm ef]⟩
  · intro x y eq
    unfold Q at eq
    split_ifs at eq <;>omega
  intro x
  unfold Q;split_ifs <;>decide
#print axioms fill
end SmallRun

-- ===== Stacks =====
namespace SmallRun
open Sesame7Cuts NoRay Sensitive
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 4000

variable {σ : Type} {k n : ℕ} {U : Table} {M : Machine σ} {Q : σ → ℕ}
         {x y : Point σ} {u v : View} {z : σ}

structure Fits (Q : σ → ℕ) (x : Point σ) (v : View) : Prop where
  q : Q x.q=v.q
  h : x.h=v.h
  l : ∀ j : ℕ, x.t (x.h-1-j)=v.l.testBit j
  r : ∀ j : ℕ, x.t (x.h+j)=v.r.testBit j

lemma look (F : Fits Q x v) : (x.t x.h).toNat=v.r%2 := by
  have := F.r 0
  simp only [Nat.cast_zero,add_zero,Nat.testBit_zero] at this
  rw [this]
  by_cases h : v.r%2=1
  · simp [h]
  rw [show v.r%2=0 by omega]
  rfl

lemma keys (E : Keyed M Q k U) (F : Fits Q x v) : slot v < 2*k := by
  have := E.bound x.q
  rw [F.q] at this
  unfold slot;omega

lemma encode (E : Keyed M Q k U) (F : Fits Q x v) (J : Jump M x y) :
    U (slot v) < 4*k ∧ Fits Q y (go v (U (slot v))) := by
  obtain ⟨b,r,h,e,m⟩ := J
  have code := E.slotEq x.q (x.t x.h) b r y.q h
  rw [look F,F.q] at code
  change U (slot v)=_ at code
  rw [code]
  refine ⟨numLe E.bound _ _ _,?_⟩
  have bit0 : b.toNat<2 := by cases b <;> decide
  have middle (c : ℕ) : Nat.testBit (2*c+b.toNat) 0=b := by
    rw [Nat.testBit_zero,show (2*c+b.toNat)%2=b.toNat by omega]
    cases b <;>rfl
  cases r with
  | true =>
    have t : go v (num Q b true y.q)=⟨Q y.q,2*v.l+b.toNat,v.r/2,v.h+1⟩ := by
      have a : (4*Q y.q+2*1+b.toNat)%2=b.toNat := by omega
      have c : (4*Q y.q+2*1+b.toNat)/4=Q y.q := by omega
      have d : (4*Q y.q+2*1+b.toNat)/2%2=1 := by omega
      simp only [go,num,sendR,Bool.toNat_true,d,beq_self_eq_true,↓reduceIte,a,c]
    rw [t]
    simp only [↓reduceIte] at e
    refine ⟨rfl,e.trans (congrArg (·+1) F.h),?_,?_⟩
    · intro j
      rw [m,e]
      cases j with
      | zero => simpa using (middle v.l).symm
      | succ j =>
        change _ = Nat.testBit (2*v.l+b.toNat) (j+1)
        rw [Nat.testBit_add_one,show (2*v.l+b.toNat)/2=v.l by omega]
        rw [ite_eq_right (by omega : ¬ x.h+1-1-↑(j+1:ℕ)=x.h)]
        rw [show x.h+1-1-↑(j+1:ℕ)=x.h-1-j by omega]
        exact F.l j
    intro j
    rw [m,e,ite_eq_right (by omega : ¬x.h+1+j=x.h)]
    change _=Nat.testBit (v.r/2) j
    rw [Nat.testBit_div_two,show x.h+1+j=x.h+↑(j+1:ℕ) by omega]
    exact F.r _
  | false =>
    have t : go v (num Q b false y.q)=
        ⟨Q y.q,v.l/2,4*(v.r/2)+2*b.toNat+v.l%2,v.h-1⟩ := by
      have a : (4*Q y.q+2*0+b.toNat)%2=b.toNat := by omega
      have c : (4*Q y.q+2*0+b.toNat)/4=Q y.q := by omega
      have d : (4*Q y.q+2*0+b.toNat)/2%2=0 := by omega
      simp only [go,num,sendR,Bool.toNat_false,d,a,c]
      rfl
    rw [t]
    change y.h=x.h+(-1) at e
    have e' : y.h=x.h-1 := by omega
    refine ⟨rfl,by change _=v.h-1;rw [e',F.h],?_,?_⟩
    · intro j
      rw [m,e',ite_eq_right (by omega : ¬x.h-1-1-j=x.h)]
      change _=Nat.testBit (v.l/2) j
      rw [Nat.testBit_div_two,show x.h-1-1-j=x.h-1-↑(j+1:ℕ) by omega]
      exact F.l _
    intro j
    rw [m,e']
    change _=Nat.testBit (4*(v.r/2)+2*b.toNat+v.l%2) j
    cases j with
    | zero =>
      have l := F.l 0
      simp only [Nat.cast_zero,sub_zero,Nat.testBit_zero] at l
      rw [Nat.cast_zero,add_zero,ite_eq_right (by omega : ¬x.h-1=x.h),l,Nat.testBit_zero,
        show (4*(v.r/2)+2*b.toNat+v.l%2)%2=v.l%2 by omega]
    | succ j =>
      rw [Nat.testBit_succ,show (4*(v.r/2)+2*b.toNat+v.l%2)/2=2*(v.r/2)+b.toNat by omega,
          show x.h-1+↑(j+1:ℕ)=x.h+j by omega]
      cases j with
      | zero => rw [Nat.cast_zero,add_zero,ite_eq_left rfl,middle]
      | succ j =>
        rw [Nat.testBit_succ,show (2*(v.r/2)+b.toNat)/2=v.r/2 by omega,
          Nat.testBit_div_two,ite_eq_right (by omega : ¬x.h+↑(j+1:ℕ)=x.h)]
        exact F.r _

#print axioms encode
end SmallRun

-- ===== FinalBits =====
namespace SmallRun
open Sesame7Cuts NoRay Sensitive
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 4000

variable {σ : Type} {k n : ℕ} {U : Table} {M : Machine σ} {Q : σ → ℕ}
         {x y : Point σ} {u v : View} {z : σ}

/-- Last seven transitions do not depend on the absolute final head. -/
lemma endReached {l : Log σ} (E : Keyed M Q k U) (P : Path M x l y)
    {L R : ℕ} (w : Reach k U L R v) (a : Fits Q x v) :
    ∃ u, Reach k U L R u ∧ Fits Q y u := by
  induction P generalizing v with
  | nil => exact ⟨v,w,a⟩
  | more e _ ih => exact ih (.more w (keys E a)) (encode E a e).2

lemma initial (Q : σ → ℕ) (s : σ) :
    Fits Q (Excursion.input s 1 2) ⟨Q s,0,59,0⟩ := by
  refine ⟨rfl,rfl,?_,?_⟩
  · intro i
    simp [Excursion.input,absAt,pair];omega
  intro i
  change decide ((0 ≤ (0:ℤ)+i-0 ∧ (0:ℤ)+i-0 ≤ ↑(1:ℕ)) ∨
    (↑(1:ℕ)+(2:ℤ) ≤ 0+i-0 ∧ (0:ℤ)+i-0 ≤ ↑(1:ℕ)+↑(2:ℕ)+2)) = Nat.testBit 59 i
  by_cases h : i<6
  · interval_cases i <;> decide
  rw [Nat.testBit_lt_two_pow (by
      have w := Nat.pow_le_pow_right (by decide : 0<2) (show 6 ≤ i by omega)
      exact lt_of_lt_of_le (by decide : 59<2^6) w)]
  simp only [decide_eq_false_iff_not];omega

lemma endFits {f : σ} (one : Q f=1) (eq : rel x=out f 3) (W : Fits Q x v) :
    v=⟨1,1,14,v.h⟩ := by
  have key : x.q=f := congrArg Prod.fst eq
  have r (t : ℤ) : x.t (t+x.h)=decide (t= -1 ∨ 1 ≤ t ∧ t ≤ ↑(3:ℕ)) :=
    congrFun (congrArg Prod.snd eq) t
  have left : v.l=1 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [←W.l,show x.h-1-i=(-1-↑i)+x.h by omega,r]
    cases i with
    | zero => decide
    | succ i =>
      rw [Nat.testBit_succ]
      simp;omega
  have right : v.r=14 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [←W.r,add_comm _ (i:ℤ),r]
    by_cases h : i<4
    · interval_cases i <;>decide
    rw [Nat.testBit_lt_two_pow ((show 14<2^4 by decide).trans_le
      (Nat.pow_le_pow_right (by decide) (show 4 ≤ i by omega)))]
    simp only [decide_eq_false_iff_not];omega
  have a := W.q.symm.trans ((congrArg Q key).trans one)
  exact (show v=⟨v.q,v.l,v.r,v.h⟩ by rfl).trans (by rw [a,left,right])

theorem reverseOk {s f : σ} (g : Rules M s f) (E : Keyed M Q k U) (one : Q f=1) :
    passes k U := by
  obtain ⟨n,_,h⟩ := g.unit 2 le_rfl
  have ok : run M (rel (Excursion.input s 1 2)) n=some (out f 3) := by
    rw [Excursion.input,rel_abs];exact h
  obtain ⟨l,y,P,_,eq⟩ := extract ok
  obtain ⟨u,r,w⟩ := endReached E P (.start _ _) (initial Q s)
  rw [endFits one eq w] at r
  exact lastSeven r
#print axioms reverseOk
end SmallRun

-- ===== ScanSafe =====
namespace SmallRun
open Sesame7Cuts NoRay Sensitive
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 4000

variable {σ : Type} {k n : ℕ} {U : Table} {M : Machine σ} {Q : σ → ℕ}
         {x y : Point σ} {u v : View} {z : σ}

variable {V : ℕ → View} {T : ℕ → Point σ} {i j : ℕ} {lo hi : ℤ}

lemma sameRight (a : Fits Q x u) (b : Fits Q y v) (r : u.r=v.r) :
    ∀ t : ℤ, 0 ≤ t → (rel x).2 t=(rel y).2 t := by
  intro t h
  change x.t (t+x.h)=y.t (t+y.h)
  rw [show t+x.h=x.h+t.toNat by omega,show t+y.h=y.h+t.toNat by omega,a.r,b.r,r]

lemma negative (a : Fits Q x u) (b : Fits Q y v) (l : u.l=v.l) :
    ∀ t : ℤ, t<0 → (rel x).2 t=(rel y).2 t := by
  intro t h
  change x.t (t+x.h)=y.t (t+y.h)
  rw [show t+x.h=x.h-1-(-t-1).toNat by omega,show t+y.h=y.h-1-(-t-1).toNat by omega,a.l,b.l,l]

lemma sameLeft (a : Fits Q x u) (b : Fits Q y v) (l : u.l=v.l) (c : u.r%2=v.r%2) :
    ∀ t : ℤ, t ≤ 0 → (rel x).2 t=(rel y).2 t := by
  intro t h
  rcases lt_or_eq_of_le h with lt|eq
  · exact negative a b l _ lt
  subst t
  simp only [rel,zero_add]
  have x0 := a.r 0
  have y0 := b.r 0
  simp only [Nat.cast_zero,add_zero,Nat.testBit_zero] at x0 y0
  rw [x0,y0,c]

lemma detect (inj : Function.Injective Q) (ok : ∀ s ≤ j, Fits Q (T s) (V s))
    (ij : i<j) (box : ∀ s, i<s → s<j → lo ≤ (V s).h ∧ (V s).h ≤ hi)
    (h : trap (V i) (V j) lo hi = true) : echo T i j := by
  have u := ok i ij.le
  have v := ok j le_rfl
  simp only [trap,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  refine ⟨inj (u.q.trans (h.1.trans v.q.symm)),?_⟩
  rcases h.2 with (⟨l,r⟩|⟨⟨lt,le⟩,r⟩)|⟨⟨⟨lt,le⟩,l⟩,c⟩
  · left
    intro a
    rcases lt_or_ge a 0 with b|b
    · exact negative u v l _ b
    exact sameRight u v r _ b
  · refine .inr (.inl ⟨by rw [u.h,v.h];exact lt,?_,sameRight u v r⟩)
    intro s l r
    rcases lt_or_eq_of_le l with L|rfl
    · rw [u.h,(ok _ r.le).h]
      exact le.trans (box s L r).1
    exact le_rfl
  refine .inr (.inr ⟨by rw [u.h,v.h];exact lt,?_,sameLeft u v l c⟩)
  intro s l r
  rcases lt_or_eq_of_le l with L|rfl
  · rw [u.h,(ok _ r.le).h]
    exact (box s L r).2.trans le
  exact le_rfl

lemma safe (inj : Function.Injective Q) (ok : ∀ s ≤ j, Fits Q (T s) (V s))
    (good : ∀ i < j, ¬echo T i j)
    (ij : i ≤ j) (box : ∀ s, i≤s → s<j → lo ≤ (V s).h ∧ (V s).h ≤ hi) :
    flagged (V j) (history V i) lo hi = false := by
  induction i generalizing lo hi with
  | zero => rfl
  | succ i ih =>
    have no : trap (V i) (V j) lo hi = false := by
      cases t : trap (V i) (V j) lo hi with
      | false => rfl
      | true => exact (good i ij (detect inj ok ij (fun s h => box s h) t)).elim
    rw [history,flagged,no,Bool.false_or]
    apply ih (by omega)
    intro s l r
    rcases lt_or_eq_of_le l with lt|rfl
    · have := box s lt r
      omega
    omega

#print axioms safe
end SmallRun

-- ===== Start16 =====
namespace SmallRun
open Sesame7Cuts NoRay Sensitive
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 4000

variable {σ : Type} {k n : ℕ} {U : Table} {M : Machine σ} {Q : σ → ℕ}
         {x y : Point σ} {u v : View} {z : σ}

def available (M : Machine σ) (x : Config σ) (n : ℕ) :=
  ∃ j, n ≤ j ∧ ∃ y, run M x j=some y

lemma long {a b : Config σ} (r : Hit M a b) (s : available M b n) : available M a (n+1) := by
  obtain ⟨i,h,e⟩ := r
  obtain ⟨j,l,u,d⟩ := s
  exact ⟨i+j,by omega,u,by rw [run_add,e,Option.bind_some];exact d⟩

def zero (z : σ) : Point σ := ⟨z,0,fun _ => false⟩

theorem starts {s f : σ} (g : Rules M s f) (boot : Hit M (rel (zero z)) (pair s 2 2)) :
    untilAt M (zero z) 16 := by
  suffices available M (rel (zero z)) 16 by
    obtain ⟨n,h,y,e⟩ := this
    exact cut (actual' e).1 h
  apply long boot
  apply long ((g.update 2 2 (by decide) (by decide)).1 (by decide))
  apply long ((g.update 4 2 (by decide) (by decide)).2 (by decide))
  apply long ((g.update 3 3 (by decide) (by decide)).1 (by decide))
  apply long ((g.update 6 2 (by decide) (by decide)).2 (by decide))
  apply long ((g.update 5 3 (by decide) (by decide)).1 (by decide))
  apply long ((g.update 8 2 (by decide) (by decide)).2 (by decide))
  apply long ((g.update 7 3 (by decide) (by decide)).1 (by decide))
  apply long ((g.update 10 2 (by decide) (by decide)).2 (by decide))
  apply long ((g.update 9 3 (by decide) (by decide)).2 (by decide))
  apply long ((g.update 8 4 (by decide) (by decide)).2 (by decide))
  apply long ((g.update 7 5 (by decide) (by decide)).1 (by decide))
  apply long ((g.update 12 2 (by decide) (by decide)).2 (by decide))
  apply long ((g.update 11 3 (by decide) (by decide)).1 (by decide))
  apply long ((g.update 14 2 (by decide) (by decide)).2 (by decide))
  apply long ((g.update 13 3 (by decide) (by decide)).1 (by decide))
  exact ⟨0,le_rfl,_,rfl⟩

def watch (U : Table) : ℕ → View
  | 0 => ⟨0,0,0,0⟩
  | n+1 => go (watch U n) (U (slot (watch U n)))

theorem matchesAt (E : Keyed M Q k U) (e : Q z=0) (h : untilAt M (zero z) n) :
    Fits Q (screen M (zero z) n) (watch U n) := by
  induction n with
  | zero =>
    refine ⟨e,rfl,?_,?_⟩ <;>intro i <;>simp [zero,watch,screen]
  | succ n ih => exact (encode E (ih (cut h (by omega))) (alive h (by omega))).2

variable {m : ℕ} {F : Machine (Fin m)} {s f a : Fin m} {code : Fin m → ℕ}

theorem launch (g : Rules F s f) (boot : Hit F (rel (zero a)) (pair s 2 2))
    (E : Keyed F code k U) (e : code a=0) (h : untilAt F (zero a) n) :
    Launch k U (watch U) n := by
  have good := onLegal g (by decide : 1 ≤ 2) (le_refl 2) boot.r
  refine ⟨rfl,?_,?_,fun _ _ => rfl⟩
  · intro j jn
    apply safe (T:=screen F (zero a)) E.uniq
    · intro i ij;exact matchesAt E e (cut h (by omega))
    · intro i ij;exact good i j ij (cut h jn)
    · exact le_rfl
    intro i lo hi;omega
  intro i hi
  exact (encode E (matchesAt E e (cut h hi.le)) (alive h hi)).1

#print axioms starts
#print axioms launch
end SmallRun

-- ===== ThreeCert =====
namespace SmallRun
open Sesame7Cuts NoRay Sensitive
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 4000

set_option maxHeartbeats 80000000 in
theorem eliminate3 : check 3 16=true := by decide +kernel
#print axioms eliminate3
end SmallRun

-- ===== Four =====
namespace SmallRun
open Sesame7Cuts NoRay Sensitive
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 4000

variable {m k n : ℕ} {M : Machine (Fin m)} {s f a : Fin m}

theorem distinct (g : Rules M s f) (boot : Hit M (rel (zero a)) (pair s 2 2)) : a≠f := by
  intro eq
  have w : (M f).1=none := by simpa [step,out] using g.halt 0
  apply starts g boot 0 (by decide)
  simp [cell,screen,zero,eq,w]

theorem accepts (g : Rules M s f) (boot : Hit M (rel (zero a)) (pair s 2 2))
    (h : untilAt M (zero a) n) (Q : Fin m → ℕ)
    (inj : Function.Injective Q) (B : ∀ z, Q z<k) (e : Q a=0) (one : Q f=1) :
    check k n ≠ true := by
  have w : (M f).1=none := by simpa [step,out] using g.halt 0
  obtain ⟨U,F⟩ := fill inj B f one w
  exact aliveSearch (launch g boot F e h) F.ok F.stop (reverseOk g F one)

/-- Unconditional lower bound for the frozen task with its blank-tape
requirement. The entry state is not assumed to be the start state. -/
theorem four (g : Rules M s f) (boot : Hit M (a,fun _ => false) (pair s 2 2)) : 4 ≤ m := by
  by_contra! small
  have r : Hit M (rel (zero a)) (pair s 2 2) := boot
  obtain ⟨Q,inj,u,e,z⟩ := threeLabels (by omega) a f (distinct g r)
  exact accepts g r (starts g r) Q inj u e z eliminate3

#print axioms four
end SmallRun

-- ===== Bounds =====
/- State count for the precise workbench behavior. For positive n the
condition boot.val = 0 specifies the same start as (0 : Fin n).
The existential for the start makes the predicate false at n = 0. -/
namespace StateRange
set_option autoImplicit false

def Solves (n : ℕ) : Prop :=
 ∃ boot : Fin n, boot.val=0 ∧ (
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
    ∃ (M : Machine n) (entry stop : Fin n),
      entry ≠ stop ∧
      reaches M (blank boot) (pair entry 2 2) ∧
      pairRules M entry ∧
      (∀ q : ℕ, 2 ≤ q → reaches M (pair entry 1 q) (output stop (q + 1))) ∧
      ∀ n : ℕ, step M (output stop n) = none)

theorem upper : Solves 19 := ⟨0,rfl,GoldbachTM.exact19⟩

theorem lower {n : ℕ} (w : Solves n) : 4 ≤ n := by
  obtain ⟨a,_,M,s,f,ne,h,p,u,t⟩ := w
  exact SmallRun.four (s:=s) (f:=f) (M:=M) (a:=a) ⟨ne,p,u,t⟩ h

open scoped Classical
theorem existsSize : ∃ n, Solves n := ⟨19,upper⟩
noncomputable def minimum := Nat.find existsSize

theorem realizes : Solves minimum := Nat.find_spec existsSize

theorem bounds : 4 ≤ minimum ∧ minimum ≤ 19 :=
  ⟨lower realizes,Nat.find_min' existsSize upper⟩

#print axioms upper
#print axioms lower
#print axioms bounds
end StateRange
