import RegularGate
namespace SmallRun.Regular
open Sesame7Cuts NoRay Sensitive
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 4800000

/-! Unbounded trajectories for the five tests are obtained by translating
actual paths. Absolute halt coordinates are not fixed. -/
variable {σ : Type} {k : ℕ} {Q : σ → ℕ} {U : Table} {M : Machine σ}
  {a b : Config σ} {u v : View} {x y : Point σ} {s f z : σ}

theorem follow {l : Log σ} (E : Keyed M Q k U) (P : Path M x l y)
    (p : Runs k U u v) (a : Fits Q x v) :
    ∃ w, Runs k U u w ∧ Fits Q y w := by
  induction P generalizing v with
  | nil => exact ⟨v,p,a⟩
  | more e _ ih =>
    obtain ⟨h,w⟩ := encode E a e
    exact ih (.next p (keys E a) h) w

structure Shape (Q : σ → ℕ) (a : Config σ) (v : View) : Prop where
  q : Q a.1=v.q
  l : ∀ i : ℕ, a.2 (-1-i)=v.l.testBit i
  r : ∀ i : ℕ, a.2 i=v.r.testBit i

lemma exactShape (F : Fits Q x v) : Shape Q (rel x) v := by
  refine ⟨F.q,?_,?_⟩
  · intro i
    change x.t (-1-i+x.h)=_
    rw [show -1-i+x.h=x.h-1-i by omega,F.l]
  intro i
  change x.t (i+x.h)=_
  rw [add_comm,F.r]

lemma pointShape (h : Shape Q a u) (z : ℤ) : Fits Q (absAt a z) {u with h:=z} := by
  refine ⟨h.q,rfl,?_,?_⟩
  · intro i
    change a.2 (z-1-i-z)=_
    rw [show z-1-i-z= -1-i by omega,h.l]
  intro i
  change a.2 (z+i-z)=_
  rw [show z+i-z=i by omega,h.r]

lemma translate (E : Keyed M Q k U) (R : Hit M a b)
    (ha : Shape Q a u) (hb : Shape Q b v) :
    ∃ z, Runs k U u {v with h:=z} := by
  obtain ⟨i,_,w⟩ := R
  have n : run M (rel (absAt a u.h)) i=some b := by simpa only [rel_abs]
  obtain ⟨l,x,p,_,t⟩ := extract n
  obtain ⟨w,r,hh⟩ := follow E p (u:=u) (v:=u) .base (pointShape ha u.h)
  have st := exactShape hh
  rw [t] at st
  have q := st.q.symm.trans hb.q
  have a : w.l=v.l := Nat.eq_of_testBit_eq fun j => (st.l j).symm.trans (hb.l j)
  have b : w.r=v.r := Nat.eq_of_testBit_eq fun j => (st.r j).symm.trans (hb.r j)
  have e : w={v with h:=w.h} := by
    rw [←q,←a,←b]
  exact ⟨w.h,e ▸ r⟩

lemma digits {R : ℕ} (r : R<512) (tail : ∀ i : ℕ, 9 ≤ i → a.2 i=false)
    (short : ∀ i : ℕ, i<9 → a.2 i=R.testBit i) (i : ℕ) :
    a.2 i=R.testBit i := by
  by_cases h : i<9
  · exact short _ h
  rw [tail i (by omega),Nat.testBit_lt_two_pow (r.trans_le (show 512≤2^i from
    Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 9 ≤ i by omega)))]

lemma pairShape (s : σ) (Q : σ → ℕ) {p q R : ℕ} (lim : p+q ≤ 6) (r : R<512)
    (small : ∀ i : ℕ, i<9 →
      decide ((0 ≤ (i:ℤ) ∧ (i:ℤ) ≤ p) ∨
       ((p:ℤ)+2 ≤ i ∧ (i:ℤ) ≤ (p:ℤ)+q+2))=R.testBit i) :
    Shape Q (pair s p q) ⟨Q s,0,R,0⟩ := by
  refine ⟨rfl,?_,digits (a:=pair s p q) r ?_ small⟩
  · intro i;simp [pair];omega
  intro i l;simp [pair];omega

lemma outShape (f : σ) (u : Q f=1) {q R : ℕ} (lim : q≤8) (r : R<512)
    (small : ∀ i : ℕ, i<9 → decide ((i:ℤ)= -1 ∨
        (1 ≤ (i:ℤ) ∧ (i:ℤ) ≤ q))=R.testBit i) :
    Shape Q (out f q) ⟨1,1,R,0⟩ := by
  refine ⟨u,?_,digits (a:=out f q) r ?_ small⟩
  · intro i
    cases i with
    | zero => simp [out]
    | succ i => rw [Nat.testBit_succ];simp [out];omega
  intro i l;simp [out];omega

theorem fiveTests (g : Rules M s f) (boot : Hit M (z,fun _ => false) (pair s 2 2))
    (E : Keyed M Q k U) (zero : Q z=0) (one : Q f=1) : required k U (Q s) := by
  have B : Shape Q (z,fun _ => false) ⟨0,0,0,0⟩ :=
    ⟨zero,by intro i;simp,by intro i;simp⟩
  have P12 := pairShape s Q (p:=1) (q:=2) (R:=59) (by decide) (by decide)
    (by intro i h;interval_cases i <;>decide)
  have P13 := pairShape s Q (p:=1) (q:=3) (R:=123) (by decide) (by decide)
    (by intro i h;interval_cases i <;>decide)
  have P22 := pairShape s Q (p:=2) (q:=2) (R:=119) (by decide) (by decide)
    (by intro i h;interval_cases i <;>decide)
  have P24 := pairShape s Q (p:=2) (q:=4) (R:=503) (by decide) (by decide)
    (by intro i h;interval_cases i <;>decide)
  have P42 := pairShape s Q (p:=4) (q:=2) (R:=479) (by decide) (by decide)
    (by intro i h;interval_cases i <;>decide)
  have P15 := pairShape s Q (p:=1) (q:=5) (R:=507) (by decide) (by decide)
    (by intro i h;interval_cases i <;>decide)
  have O3 := outShape f one (q:=3) (R:=14) (by decide) (by decide)
    (by intro i h;interval_cases i <;>decide)
  have O4 := outShape f one (q:=4) (R:=30) (by decide) (by decide)
    (by intro i h;interval_cases i <;>decide)
  intro j
  match j with
  | 0 => exact translate E (g.unit 2 le_rfl) P12 O3
  | 1 => exact translate E boot B P22
  | 2 => exact translate E ((g.update 2 2 le_rfl le_rfl).1 (by decide)) P22 P42
  | 3 => exact translate E ((g.update 2 4 le_rfl (by decide)).2 (by decide)) P24 P15
  | _+4 => exact translate E (g.unit 3 (by decide)) P13 O4

#print axioms fiveTests
end SmallRun.Regular
