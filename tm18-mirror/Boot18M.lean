/-
Copyright (c) 2026 Marscarponetomako. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PulseBarrier

/-!
Separate example. A table extending mirror0 boots, but fails the very first
prime-pair instance. Its entry-on-zero instruction is 0RJ, so the preceding
obstruction does not apply to this table.
-/
namespace MirrorPulse.Example
set_option autoImplicit false
set_option maxRecDepth 8192

def T : Machine 18 := ![
   (some (false, true, 10), some (true, true, 0)),
   (some (false, false, 12), some (false, true, 1)),
   (none, some (false, true, 1)),
   (some (true, false, 9), some (true, false, 16)),
   (some (false, false, 15), some (true, false, 4)),
   (some (true, false, 12), some (false, true, 5)),
   (some (true, false, 6), some (false, false, 7)),
   (some (true, false, 8), some (true, false, 7)),
   (some (false, true, 0), some (false, true, 11)),
   (some (true, false, 16), some (true, true, 9)),
   (some (true, true, 15), some (true, true, 13)),
   (some (true, true, 5), some (true, true, 11)),
   (some (false, false, 6), some (true, true, 2)),
   (some (false, true, 1), some (false, true, 13)),
   (some (false, true, 9), some (false, true, 12)),
   (some (false, true, 14), some (true, false, 3)),
   (some (true, false, 4), some (false, false, 17)),
   (some (false, true, 14), some (true, false, 17))]

def initial : Fin 18 := 10 -- K, before relabeling
def stop : Fin 18 := 2 -- C
def empty : Tape := ⟨initial, [], false, []⟩
def input22 : Tape := ⟨entry, [], true, [true,true,false,true,true,true]⟩
def bootEnd : Tape := ⟨entry, [false,false], true, [true,true,false,true,true,true]⟩
def last : Tape := ⟨stop, [true,false,false,true,false,true,false], false, [true,true,true]⟩

theorem agrees : Agrees 0 T := by
  have matchTable : ∀ r : Fin 18, ∀ b : Bool,
      instr (candidate 0) r b = none ∨ instr (candidate 0) r b = instr T r b := by
    decide +kernel
  intro r b v h
  rcases matchTable r b with h0 | h0
  · rw [h] at h0
    contradiction
  · exact h0.symm.trans h

theorem self : ExtendsTable T T := fun _ _ _ h => h

theorem view_empty : view empty = blank initial := by
  apply Prod.ext
  · rfl
  funext j
  cases j with
  | ofNat n => cases n <;> rfl
  | negSucc n => rfl

theorem boot : run T (blank initial) 23 = some (pair entry 2 2) := by
  have steps := iterate_sound self (show iterate T empty 23 = some bootEnd by decide +kernel)
  have at22 : view bootEnd = pair entry 2 2 := by apply bounded_pair <;> decide +kernel
  rwa [view_empty, at22] at steps

theorem view22 : view input22 = pair entry 2 2 := by apply bounded_pair <;> decide +kernel

theorem fatal : run T (pair entry 2 2) 40 = some (view last) ∧
    step T (view last) = none := by
  have steps := iterate_sound self (show iterate T input22 40 = some last by decide +kernel)
  rw [view22] at steps
  exact ⟨steps, rfl⟩

/-- Every entry visit through time 40 differs from the target at cell 3 or at cell -4. -/
def reject (x : Tape) : Bool :=
  x.s != entry || !(view x).2 3 || (view x).2 (-4)

theorem noHit : ¬ reaches T (pair entry 2 2) (pair entry 4 2) := by
  have test : ∀ n : Fin 41, (iterate T input22 n.val).map reject = some true := by
    decide +kernel
  rintro ⟨n, _, hn⟩
  have hle : n ≤ 40 := before_halt hn fatal.1 fatal.2
  have h := test ⟨n, by omega⟩
  change (iterate T input22 n).map reject = some true at h
  obtain ⟨y, hy, hbad⟩ := Option.map_eq_some_iff.mp h
  have v := iterate_sound self hy
  rw [view22, hn, Option.some.injEq] at v
  change ((view y).1 != entry || !(view y).2 3 || (view y).2 (-4)) = true at hbad
  rw [← v] at hbad
  revert hbad
  decide +kernel

theorem fails : ¬ pairRules T entry := by
  intro h
  exact noHit ((h 2 2 (by decide) (by decide)).1 (by decide))

#print axioms MirrorPulse.Example.agrees
#print axioms MirrorPulse.Example.boot
#print axioms MirrorPulse.Example.fatal
#print axioms MirrorPulse.Example.noHit
#print axioms MirrorPulse.Example.fails

end MirrorPulse.Example
