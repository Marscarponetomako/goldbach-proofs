import RegularBridge
namespace SmallRun.Regular
open Sesame7Cuts NoRay Sensitive
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 4800000

/-! Choose labels 0 for the blank state and 1 for the stop state. If
the first destination is distinct from them it receives label 2. Neither
the direction nor the write bit of the first transition is prescribed. -/

variable {M : Machine (Fin 4)} {s f a : Fin 4}

lemma labels (a f v : Fin 4) (af : a≠f) :
    ∃ Q : Fin 4 → ℕ, Function.Injective Q ∧ (∀ z, Q z<4) ∧
      Q a=0 ∧ Q f=1 ∧ Q v<3 := by
  let key := fun (i j c x : Fin 4) =>
    if x=i then 0 else if x=j then 1 else if x=c then 2 else (3:ℕ)
  have finite : ∀ i j t : Fin 4, i≠j → ∃ c : Fin 4,
      (∀ x y, key i j c x=key i j c y → x=y) ∧ (∀ x, key i j c x<4) ∧
        key i j c i=0 ∧ key i j c j=1 ∧ key i j c t<3 := by
    unfold key
    decide +kernel
  obtain ⟨c,inj,h⟩ := finite a f v af
  exact ⟨key a f c,fun {x y} => inj x y,h⟩

theorem witness4 (g : Rules M s f)
    (boot : Hit M (a,fun _ => false) (pair s 2 2)) :
    ∃ U : Table, Hope U ∧ U 0<12 := by
  have r : Hit M (rel (zero a)) (pair s 2 2) := boot
  have time := starts g r
  have alive0 : (M a).1 ≠ none := by
    have h := time 0 (by decide)
    simpa [Sensitive.active,cell,screen,zero] using h
  obtain ⟨b,d,v,m⟩ : ∃ b d v, (M a).1=some (b,d,v) := by
    cases j : (M a).1 with
    | none => exact (alive0 j).elim
    | some t => exact ⟨t.1,t.2.1,t.2.2,rfl⟩
  obtain ⟨Q,inj,B,e,o,l⟩ := labels a f v (distinct g r)
  have w : (M f).1=none := by simpa [step,out] using g.halt 0
  obtain ⟨U,F⟩ := fill inj B f o w
  refine ⟨U,⟨F.stop,F.ok,⟨_,launch g r F e time⟩,reverseOk g F o,
    ⟨Q s,B _,fun h => g.neq (inj (h.trans o.symm)),fiveTests g boot F e o⟩⟩,?_⟩
  have t := F.slotEq a false b d v m
  simp only [e,Nat.mul_zero,Bool.toNat_false,Nat.zero_add] at t
  rw [t]
  cases b <;> cases d <;> simp only [num,Bool.toNat_false,Bool.toNat_true] <;> omega

theorem lift (done : ∀ U, Hope U → U 0<12 → False)
    {n : ℕ} {M : Machine (Fin n)} {s f a : Fin n}
    (g : Rules M s f) (boot : Hit M (a,fun _ => false) (pair s 2 2)) : 5 ≤ n := by
  have b := four g boot
  by_contra! bad
  have : n=4 := by omega
  subst n
  obtain ⟨U,h,l⟩ := witness4 g boot
  exact done U h l

#print axioms lift
end SmallRun.Regular
