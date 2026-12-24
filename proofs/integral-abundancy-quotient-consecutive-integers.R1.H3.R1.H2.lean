import OMAReductions.R_integral_abundancy_quotient_consecutive_integers_R1_H3_R1

/-!
For the Euclid–Euler classification below, the three auxiliary theorems
come from Mathlib's Archive via the proof of oeis-a239546.R1.H1.
Copyright (c) 2020 Aaron Anderson. Released under Apache 2.0.
https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Archive/Wiedijk100Theorems/PerfectNumbers.lean
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ce786d3d73e2f20428188798c27a3e85df8d53b6/proofs/oeis-a239546.R1.H1.lean#L14-L71 (via LTS Wiki)
namespace AdjacentPerfect
open ArithmeticFunction Finset
open scoped sigma

theorem sigma_two_pow_eq_mersenne_succ (k : ℕ) : σ 1 (2 ^ k) = mersenne (k + 1) := by
  simp_rw [sigma_one_apply, mersenne, ← one_add_one_eq_two, ← geom_sum_mul_add 1 (k + 1)]
  norm_num

theorem eq_two_pow_mul_odd {n : ℕ} (hpos : 0 < n) : ∃ k m : ℕ, n = 2 ^ k * m ∧ ¬Even m := by
  have h := Nat.finiteMultiplicity_iff.2 ⟨Nat.prime_two.ne_one, hpos⟩
  obtain ⟨m, hm⟩ := pow_multiplicity_dvd 2 n
  use multiplicity 2 n, m
  refine ⟨hm, ?_⟩
  rw [even_iff_two_dvd]
  have hg := h.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _)
  contrapose hg
  rcases hg with ⟨k, rfl⟩
  apply Dvd.intro k
  rw [pow_succ, mul_assoc, ← hm]

theorem eq_two_pow_mul_prime_mersenne_of_even_perfect {n : ℕ} (ev : Even n) (perf : Nat.Perfect n) :
    ∃ k : ℕ, Nat.Prime (mersenne (k + 1)) ∧ n = 2 ^ k * mersenne (k + 1) := by
  have hpos := perf.2
  rcases eq_two_pow_mul_odd hpos with ⟨k, m, rfl, hm⟩
  use k
  rw [even_iff_two_dvd] at hm
  rw [Nat.perfect_iff_sum_divisors_eq_two_mul hpos, ← sigma_one_apply,
    isMultiplicative_sigma.map_mul_of_coprime (Nat.prime_two.coprime_pow_of_not_dvd hm).symm,
    sigma_two_pow_eq_mersenne_succ, ← mul_assoc, ← pow_succ'] at perf
  obtain ⟨j, rfl⟩ := ((Odd.coprime_two_right (by simp)).pow_right _).dvd_of_dvd_mul_left
    (Dvd.intro _ perf)
  rw [← mul_assoc, mul_comm _ (mersenne _), mul_assoc] at perf
  have h := mul_left_cancel₀ (by positivity) perf
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self, ← succ_mersenne, add_mul,
    one_mul, add_comm] at h
  have hj := add_left_cancel h
  cases Nat.sum_properDivisors_dvd (by rw [hj]; apply Dvd.intro_left (mersenne (k + 1)) rfl) with
  | inl h_1 =>
    have j1 : j = 1 := Eq.trans hj.symm h_1
    rw [j1, mul_one, Nat.sum_properDivisors_eq_one_iff_prime] at h_1
    simp [h_1, j1]
  | inr h_1 =>
    have jcon := Eq.trans hj.symm h_1
    rw [← one_mul j, ← mul_assoc, mul_one] at jcon
    have jcon2 := mul_right_cancel₀ ?_ jcon
    · exfalso
      match k with
      | 0 =>
        apply hm
        rw [← jcon2, pow_zero, one_mul, one_mul] at ev
        rw [← jcon2, one_mul]
        exact even_iff_two_dvd.mp ev
      | .succ k =>
        apply ne_of_lt _ jcon2
        rw [mersenne, ← Nat.pred_eq_sub_one, Nat.lt_pred_iff, ← pow_one (Nat.succ 1)]
        apply pow_lt_pow_right₀ (Nat.lt_succ_self 1) (Nat.succ_lt_succ k.succ_pos)
    contrapose hm
    simp [hm]

end AdjacentPerfect

namespace SmallMultiperfect
open ArithmeticFunction Finset
open scoped sigma

def S (p t : ℕ) := ∑ i ∈ range t, p^i

lemma step (p t : ℕ) : S p (t+1) = p * S p t + 1 := geom_sum_succ

lemma no_common {p : ℕ} (hp : Nat.Prime p) (t : ℕ) : (S p (t+1)).Coprime p := by
  rw [step, Nat.coprime_comm, hp.coprime_iff_not_dvd]
  intro d
  exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_mul_right p (S p t))).mp d)

end SmallMultiperfect

namespace Abundancy
open ArithmeticFunction Finset SmallMultiperfect
open scoped sigma

def initial (h : ℕ) := (range h).filter Nat.Prime

end Abundancy

/-!
A finite certificate for a uniform bound on sigma(n)^t/n^(t+1).
The local ratio for raising the exponent of p from e to e+1 is
(1+1/(p*S(p,e+1)))^t / p. This decreases with e and with p.
All certificate checks use natural numbers only.
-/

namespace Abundancy
open ArithmeticFunction Finset SmallMultiperfect
open scoped sigma

def dominates (t p m e : ℕ) : Prop :=
  S p (e+1)^t * (p^m)^(t+1) ≤ S p (m+1)^t * (p^e)^(t+1)

instance (t p m e : ℕ) : Decidable (dominates t p m e) := by unfold dominates; infer_instance

def critical (t p m : ℕ) : Prop :=
  (∀ e ∈ range (m+1), dominates t p m e) ∧
  (p*S p (m+1)+1)^t ≤ (p*S p (m+1))^t*p

instance (t p m : ℕ) : Decidable (critical t p m) := by unfold critical; infer_instance

lemma later {t p q x y : ℕ} (h : x ≤ y) (hx : 0 < x) (le : q ≤ p)
    (test : (x+1)^t ≤ x^t*q) : (y+1)^t ≤ y^t*p := by
  apply le_of_mul_le_mul_right _ (show 0 < x^t by positivity)
  calc
    _ = ((y+1)*x)^t := (mul_pow _ _ _).symm
    _ ≤ ((x+1)*y)^t := Nat.pow_le_pow_left (by nlinarith) t
    _ = (x+1)^t*y^t := mul_pow _ _ _
    _ ≤ (x^t*p)*y^t := Nat.mul_le_mul_right _ (test.trans (Nat.mul_le_mul_left _ le))
    _ = _ := by ring

lemma beyond {t p m b e : ℕ} (hp : 2 ≤ p) (base : dominates t p m b)
    (tail : (p*S p (b+1)+1)^t ≤ (p*S p (b+1))^t*p)
    (h : b ≤ e) : dominates t p m e := by
  induction e, h using Nat.le_induction with
  | base => exact base
  | succ e h ih =>
    have stepup : S p (e+1+1)^t ≤ S p (e+1)^t*p^(t+1) := by
      have sub : S p (b+1) ≤ S p (e+1) :=
        sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => Nat.zero_le _)
      have pos : 0 < p*S p (b+1) := by rw [step]; positivity
      have lt := later (Nat.mul_le_mul_left p sub) pos le_rfl tail
      rw [step p (e+1)]
      convert lt using 1
      rw [mul_pow,pow_succ]
      ring
    unfold dominates at *
    calc
      _ ≤ S p (e+1)^t*p^(t+1)*(p^m)^(t+1) := Nat.mul_le_mul_right _ stepup
      _ = S p (e+1)^t*(p^m)^(t+1)*p^(t+1) := by ring
      _ ≤ S p (m+1)^t*(p^e)^(t+1)*p^(t+1) := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [pow_succ p e, mul_pow, mul_assoc]

lemma peak {t p m : ℕ} (hp : 2 ≤ p) (ok : critical t p m) (e : ℕ) :
    dominates t p m e := by
  rcases le_total e m with h|h
  · exact ok.1 _ (mem_range.mpr (by omega))
  exact beyond hp le_rfl ok.2 h

lemma outside {t p h : ℕ} (hh : 2 ≤ h) (le : h ≤ p)
    (large : (h+1)^t ≤ h^t*h) : critical t p 0 := by
  constructor
  · intro e he
    rw [mem_range] at he
    have := (by omega : e = 0)
    subst e; exact le_rfl
  · rw [show S p (0+1) = 1 by simp [S], mul_one]
    exact later le (by omega) le large

def value (A : Finset ℕ) (u : ℕ → ℕ) := ∏ p ∈ A, p^(u p)
def sumValue (A : Finset ℕ) (u : ℕ → ℕ) := ∏ p ∈ A, S p (u p+1)

lemma cap_local {t h n : ℕ} (hn : 0 < n) (hh : 2 ≤ h) (u : ℕ → ℕ)
    (large : (h+1)^t ≤ h^t*h)
    (small : ∀ p ∈ initial h, dominates t p (u p) (n.factorization p)) :
    (σ 1 n)^t * (value (initial h) u)^(t+1) ≤
      (sumValue (initial h) u)^t * n^(t+1) := by
  let T := initial h
  let A := n.primeFactors ∪ T
  let m := fun p => if p ∈ T then u p else 0
  have cmp : ∀ p ∈ A, dominates t p (m p) (n.factorization p) := by
    intro p hp
    by_cases sm : p ∈ T
    · rw [show m p = u p from if_pos sm]
      exact small p sm
    · have pr := Nat.prime_of_mem_primeFactors ((mem_union.mp hp).resolve_right sm)
      have le : h ≤ p := le_of_not_gt fun a => sm (mem_filter.mpr ⟨mem_range.mpr a,pr⟩)
      rw [show m p = 0 from if_neg sm]
      exact peak pr.two_le (outside hh le large) _
  have f : ∀ p ∈ A, p ∉ n.primeFactors → n.factorization p = 0 := by
    intro p _ hp
    exact Finsupp.notMem_support_iff.mp hp
  have nv : (∏ p ∈ A, p^n.factorization p) = n := by
    conv => rhs; rw [Nat.prod_primeFactors_pow_factorization hn.ne']
    exact (prod_subset (subset_union_left)
      (fun p hp he => by rw [f p hp he,pow_zero])).symm
  have sv : (∏ p ∈ A, S p (n.factorization p+1)) = σ 1 n := by
    rw [sigma_one_apply,Nat.sum_divisors hn.ne']
    exact (prod_subset (f := fun p => S p (n.factorization p+1)) subset_union_left
      (fun p hp he => by rw [f p hp he]; simp [S])).symm
  have mm : (∏ p ∈ A, p^(m p)) = value T u := by
    calc
      _ = ∏ p ∈ T, p^(m p) := (prod_subset subset_union_right (by
        intro p _ he
        simp [m,he])).symm
      _ = _ := prod_congr rfl fun p hp => by simp [m,hp]
  have sm : (∏ p ∈ A, S p (m p+1)) = sumValue T u := by
    calc
      _ = ∏ p ∈ T, S p (m p+1) := (prod_subset subset_union_right (by
        intro p _ he
        simp [m,he,S])).symm
      _ = _ := prod_congr rfl fun p hp => by simp [m,hp]
  unfold dominates at cmp
  have cv := prod_le_prod (fun p _ => Nat.zero_le _) cmp
  simp only [prod_mul_distrib,prod_pow,sv,mm,sm,nv] at cv
  exact cv

end Abundancy

/-!
Numerical primality certificates for the odd-perfect-number argument.
Check the order criterion from Mathlib for each listed integer. All modular
identities are checked by kernel reduction on natural numbers.
-/

namespace Abundancy
open ArithmeticFunction Finset SmallMultiperfect
open scoped sigma

def residue (p a : ℕ) : ℕ → ℕ → ℕ
  | 0, e => a^e % p
  | f+1, e => (residue p a f (e/2) ^ 2 * a^(e%2)) % p

lemma residue_eq (p a f e : ℕ) : (residue p a f e : ZMod p) = (a : ZMod p)^e := by
  induction f generalizing e with
  | zero => rw [residue, ZMod.natCast_mod, Nat.cast_pow]
  | succ f ih =>
    rw [residue, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, ih,
      ← pow_mul, ← pow_add, show e/2*2+e%2 = e by omega]

lemma prime_part {q : ℕ} (hq : q.Prime) {L : List ℕ}
    (hl : ∀ r ∈ L, Nat.Prime r) (d : q ∣ L.prod) : q ∈ L := by
  induction L with
  | nil => exact (hq.not_dvd_one d).elim
  | cons a L ih =>
    rw [List.prod_cons] at d
    rcases hq.dvd_mul.mp d with f | f
    · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hq
        (hl _ (List.mem_cons.mpr (.inl rfl)))).mp f))
    · exact List.mem_cons.mpr (.inr (ih (fun r hr => hl r (List.mem_cons.mpr (.inr hr))) f))

lemma witness (p a : ℕ) (L : List ℕ) (hl : ∀ r ∈ L, Nat.Prime r)
    (test : 1 < p ∧ p-1 = L.prod ∧ residue p a 64 (p-1) = 1 ∧
      ∀ q ∈ L, residue p a 64 ((p-1)/q) % p ≠ 1) : Nat.Prime p := by
  obtain ⟨hp,e,v,w⟩ := test
  let : Fact (1 < p) := ⟨hp⟩
  apply lucas_primality p (a : ZMod p)
  · rw [← residue_eq p a 64,v,Nat.cast_one]
  intro q hq d x
  rw [e] at d
  apply w q (prime_part hq hl d)
  rw [← ZMod.val_natCast,residue_eq,x,ZMod.val_one]

end Abundancy

namespace Abundancy
open ArithmeticFunction Finset SmallMultiperfect
open scoped sigma

def B : ℕ := 1624996365259988015417170889385825904

structure Candidate (n : ℕ) : Prop where
  pos : 0 < n
  ub : n ≤ B
  perfect : σ 1 n = 2*n
  odd : ¬ 2 ∣ n
  three : ¬ 3 ∣ n

namespace Candidate
variable {n : ℕ} (a : Candidate n)
include a

lemma not3 : ¬ 3 ∣ 2*n := fun h => a.three ((Nat.prime_three.dvd_mul.mp h).resolve_left (by decide))
lemma not4 : ¬ 4 ∣ 2*n := by
  intro h
  exact a.odd (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) h)

lemma part {p : ℕ} (hp : Nat.Prime p) : S p (n.factorization p+1) ∣ 2*n := by
  by_cases d : p ∣ n
  · rw [← a.perfect,sigma_one_apply,Nat.sum_divisors a.pos.ne']
    exact dvd_prod_of_mem (fun q => S q (n.factorization q+1))
      (Nat.mem_primeFactors.mpr ⟨hp,d,a.pos.ne'⟩)
  · rw [Nat.factorization_eq_zero_of_not_dvd d]
    simp [S]

lemma power_bound {p : ℕ} (hp : Nat.Prime p) :
    p^(n.factorization p) * p^(n.factorization p) ≤ 2*B := by
  have d := ((no_common hp (n.factorization p)).pow_right (n.factorization p)).symm
    |>.mul_dvd_of_dvd_of_dvd (dvd_mul_of_dvd_right (Nat.ordProj_dvd n p) 2) (a.part hp)
  have e : p^(n.factorization p) ≤ S p (n.factorization p+1) := by
    rw [S, geom_sum_succ']
    exact Nat.le_add_right _ _
  exact (Nat.mul_le_mul_left _ e).trans ((Nat.le_of_dvd
    (by have := a.pos; positivity) d).trans (Nat.mul_le_mul_left 2 a.ub))

lemma reject (p k : ℕ) (L : List ℕ) (hp : Nat.Prime p)
    (test : ¬ p ∣ 2 ∧ 2*B < p^k*p^k ∧
       ∀ e ∈ range k, 0 < e → ∃ q ∈ L, q ∣ S p (e+1))
    (forbid : ∀ q ∈ L, ¬ q ∣ 2*n) : ¬ p ∣ 2*n := by
  intro d
  obtain ⟨ne,bound,forced⟩ := test
  have dp := (hp.dvd_mul.mp d).resolve_left ne
  have pos := hp.factorization_pos_of_dvd a.pos.ne' dp
  have lt : n.factorization p < k := by
    by_contra! h
    have le := Nat.pow_le_pow_right hp.pos h
    exact bound.not_ge ((Nat.mul_le_mul le le).trans (a.power_bound hp))
  obtain ⟨q,hq,dq⟩ := forced _ (mem_range.mpr lt) pos
  exact forbid q hq (dq.trans (a.part hp))

end Candidate
end Abundancy

namespace Abundancy
namespace Candidate
open Finset SmallMultiperfect


private theorem cert2 : Nat.Prime 2 := by decide +kernel
private theorem cert3 : Nat.Prime 3 := by decide +kernel
private theorem cert5 : Nat.Prime 5 := by decide +kernel
private theorem cert7 : Nat.Prime 7 := by decide +kernel
private theorem cert11 : Nat.Prime 11 := by decide +kernel
private theorem cert13 : Nat.Prime 13 := by decide +kernel
private theorem cert17 : Nat.Prime 17 := by decide +kernel
private theorem cert19 : Nat.Prime 19 := by decide +kernel
private theorem cert23 : Nat.Prime 23 := by decide +kernel
private theorem cert31 : Nat.Prime 31 := by decide +kernel
private theorem cert37 : Nat.Prime 37 := by decide +kernel
private theorem cert43 : Nat.Prime 43 := by decide +kernel
private theorem cert73 : Nat.Prime 73 := by decide +kernel
private theorem cert79 : Nat.Prime 79 := by decide +kernel
private theorem cert83 : Nat.Prime 83 := by decide +kernel
private theorem cert89 : Nat.Prime 89 := by decide +kernel
private theorem cert103 : Nat.Prime 103 := by decide +kernel
private theorem cert109 : Nat.Prime 109 := by decide +kernel
private theorem cert127 : Nat.Prime 127 := by decide +kernel
private theorem cert139 : Nat.Prime 139 := by decide +kernel
private theorem cert149 : Nat.Prime 149 := by decide +kernel
private theorem cert163 : Nat.Prime 163 := by decide +kernel
private theorem cert173 : Nat.Prime 173 := by decide +kernel
private theorem cert181 : Nat.Prime 181 := by decide +kernel
private theorem cert193 : Nat.Prime 193 := by decide +kernel
private theorem cert263 : Nat.Prime 263 := by decide +kernel
private theorem cert283 : Nat.Prime 283 := by decide +kernel
private theorem cert647 : Nat.Prime 647 := by decide +kernel
private theorem cert1063 : Nat.Prime 1063 := by decide +kernel
private theorem cert1123 : Nat.Prime 1123 := by decide +kernel
set_option maxRecDepth 8192 in
private theorem cert1283 : Nat.Prime 1283 := by decide +kernel
set_option maxRecDepth 8192 in
private theorem cert2801 : Nat.Prime 2801 := by decide +kernel
set_option maxRecDepth 8192 in
private theorem cert3593 : Nat.Prime 3593 := by decide +kernel
set_option maxRecDepth 8192 in
private theorem cert4733 : Nat.Prime 4733 := by decide +kernel
private theorem cert5839 : Nat.Prime 5839 :=
  witness 5839 6 [2, 3, 7, 139]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert3, cert7, cert139, by simp⟩)
    (by decide +kernel)

private theorem cert9613 : Nat.Prime 9613 :=
  witness 9613 2 [2, 2, 3, 3, 3, 89]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert3, cert3, cert3, cert89, by simp⟩)
    (by decide +kernel)

private theorem cert9811 : Nat.Prime 9811 :=
  witness 9811 3 [2, 3, 3, 5, 109]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert3, cert3, cert5, cert109, by simp⟩)
    (by decide +kernel)

private theorem cert12959 : Nat.Prime 12959 :=
  witness 12959 7 [2, 11, 19, 31]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert11, cert19, cert31, by simp⟩)
    (by decide +kernel)

private theorem cert14009 : Nat.Prime 14009 :=
  witness 14009 3 [2, 2, 2, 17, 103]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert2, cert17, cert103, by simp⟩)
    (by decide +kernel)

private theorem cert15913 : Nat.Prime 15913 :=
  witness 15913 5 [2, 2, 2, 3, 3, 13, 17]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert2, cert3, cert3, cert13, cert17, by simp⟩)
    (by decide +kernel)

private theorem cert18427 : Nat.Prime 18427 :=
  witness 18427 2 [2, 3, 37, 83]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert3, cert37, cert83, by simp⟩)
    (by decide +kernel)

private theorem cert19073 : Nat.Prime 19073 :=
  witness 19073 3 [2, 2, 2, 2, 2, 2, 2, 149]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert2, cert2, cert2, cert2, cert2, cert149, by simp⟩)
    (by decide +kernel)

private theorem cert19571 : Nat.Prime 19571 :=
  witness 19571 2 [2, 5, 19, 103]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert5, cert19, cert103, by simp⟩)
    (by decide +kernel)

private theorem cert21617 : Nat.Prime 21617 :=
  witness 21617 3 [2, 2, 2, 2, 7, 193]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert2, cert2, cert7, cert193, by simp⟩)
    (by decide +kernel)

private theorem cert23473 : Nat.Prime 23473 :=
  witness 23473 5 [2, 2, 2, 2, 3, 3, 163]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert2, cert2, cert3, cert3, cert163, by simp⟩)
    (by decide +kernel)

private theorem cert57679 : Nat.Prime 57679 :=
  witness 57679 3 [2, 3, 9613]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert3, cert9613, by simp⟩)
    (by decide +kernel)

private theorem cert88129 : Nat.Prime 88129 :=
  witness 88129 11 [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 17]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert2, cert2, cert2, cert2, cert3, cert3, cert3, cert3, cert17, by simp⟩)
    (by decide +kernel)

private theorem cert110563 : Nat.Prime 110563 :=
  witness 110563 2 [2, 3, 18427]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert3, cert18427, by simp⟩)
    (by decide +kernel)

private theorem cert125731 : Nat.Prime 125731 :=
  witness 125731 11 [2, 3, 3, 5, 11, 127]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert3, cert3, cert5, cert11, cert127, by simp⟩)
    (by decide +kernel)

private theorem cert140839 : Nat.Prime 140839 :=
  witness 140839 6 [2, 3, 23473]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert3, cert23473, by simp⟩)
    (by decide +kernel)

private theorem cert238639 : Nat.Prime 238639 :=
  witness 238639 3 [2, 3, 31, 1283]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert3, cert31, cert1283, by simp⟩)
    (by decide +kernel)

private theorem cert563357 : Nat.Prime 563357 :=
  witness 563357 2 [2, 2, 140839]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert140839, by simp⟩)
    (by decide +kernel)

private theorem cert576791 : Nat.Prime 576791 :=
  witness 576791 13 [2, 5, 57679]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert5, cert57679, by simp⟩)
    (by decide +kernel)

private theorem cert1080851 : Nat.Prime 1080851 :=
  witness 1080851 2 [2, 5, 5, 21617]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert5, cert5, cert21617, by simp⟩)
    (by decide +kernel)

private theorem cert2643871 : Nat.Prime 2643871 :=
  witness 2643871 3 [2, 3, 5, 88129]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert3, cert5, cert88129, by simp⟩)
    (by decide +kernel)

private theorem cert3500201 : Nat.Prime 3500201 :=
  witness 3500201 3 [2, 2, 2, 5, 5, 11, 37, 43]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert2, cert5, cert5, cert11, cert37, cert43, by simp⟩)
    (by decide +kernel)

private theorem cert5064511 : Nat.Prime 5064511 :=
  witness 5064511 11 [2, 3, 5, 11, 103, 149]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert3, cert5, cert11, cert103, cert149, by simp⟩)
    (by decide +kernel)

private theorem cert6294091 : Nat.Prime 6294091 :=
  witness 6294091 10 [2, 3, 5, 11, 19073]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert3, cert5, cert11, cert19073, by simp⟩)
    (by decide +kernel)

private theorem cert13948027 : Nat.Prime 13948027 :=
  witness 13948027 3 [2, 3, 647, 3593]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert3, cert647, cert3593, by simp⟩)
    (by decide +kernel)

private theorem cert22406023 : Nat.Prime 22406023 :=
  witness 22406023 5 [2, 3, 3, 263, 4733]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert3, cert3, cert263, cert4733, by simp⟩)
    (by decide +kernel)

private theorem cert213567331 : Nat.Prime 213567331 :=
  witness 213567331 3 [2, 3, 5, 37, 181, 1063]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert3, cert5, cert37, cert181, cert1063, by simp⟩)
    (by decide +kernel)

private theorem cert3664405207 : Nat.Prime 3664405207 :=
  witness 3664405207 3 [2, 3, 3, 7, 11, 2643871]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert3, cert3, cert7, cert11, cert2643871, by simp⟩)
    (by decide +kernel)

private theorem cert11018941331 : Nat.Prime 11018941331 :=
  witness 11018941331 2 [2, 5, 79, 13948027]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert5, cert79, cert13948027, by simp⟩)
    (by decide +kernel)

private theorem cert16148168401 : Nat.Prime 16148168401 :=
  witness 16148168401 22 [2, 2, 2, 2, 3, 5, 5, 7, 13, 19, 43, 181]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert2, cert2, cert3, cert5, cert5, cert7, cert13, cert19, cert43, cert181, by simp⟩)
    (by decide +kernel)

private theorem cert113990869481 : Nat.Prime 113990869481 :=
  witness 113990869481 3 [2, 2, 2, 5, 23, 73, 173, 9811]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert2, cert5, cert23, cert73, cert173, cert9811, by simp⟩)
    (by decide +kernel)

private theorem cert749692961321 : Nat.Prime 749692961321 :=
  witness 749692961321 3 [2, 2, 2, 5, 17, 19, 103, 563357]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert2, cert5, cert17, cert19, cert103, cert563357, by simp⟩)
    (by decide +kernel)

private theorem cert2157039208787 : Nat.Prime 2157039208787 :=
  witness 2157039208787 2 [2, 7, 11, 12959, 1080851]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert7, cert11, cert12959, cert1080851, by simp⟩)
    (by decide +kernel)

private theorem cert4534166740403 : Nat.Prime 4534166740403 :=
  witness 4534166740403 2 [2, 13, 19, 15913, 576791]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert13, cert19, cert15913, cert576791, by simp⟩)
    (by decide +kernel)

private theorem cert29342982506103941 : Nat.Prime 29342982506103941 :=
  witness 29342982506103941 10 [2, 2, 5, 19, 103, 749692961321]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert5, cert19, cert103, cert749692961321, by simp⟩)
    (by decide +kernel)


variable {n : ℕ} (a : Candidate n)
include a

private theorem not5064511 : ¬ 5064511 ∣ 2*n :=
  a.reject 5064511 3 [3, 4] cert5064511 (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨a.not3, a.not4, by simp⟩)

private theorem not2157039208787 : ¬ 2157039208787 ∣ 2*n :=
  a.reject 2157039208787 2 [3, 4] cert2157039208787 (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨a.not3, a.not4, by simp⟩)

private theorem not283 : ¬ 283 ∣ 2*n :=
  a.reject 283 8 [3, 4, 5064511, 2157039208787] cert283 (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨a.not3, a.not4, a.not5064511, a.not2157039208787, by simp⟩)

private theorem not29342982506103941 : ¬ 29342982506103941 ∣ 2*n :=
  a.reject 29342982506103941 2 [3, 4] cert29342982506103941 (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨a.not3, a.not4, by simp⟩)

private theorem not19571 : ¬ 19571 ∣ 2*n :=
  a.reject 19571 5 [3, 4, 283, 29342982506103941] cert19571 (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨a.not3, a.not4, a.not283, a.not29342982506103941, by simp⟩)

private theorem not1123 : ¬ 1123 ∣ 2*n :=
  a.reject 1123 6 [3, 4, 19571] cert1123 (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨a.not3, a.not4, a.not19571, by simp⟩)

private theorem not213567331 : ¬ 213567331 ∣ 2*n :=
  a.reject 213567331 3 [3, 4] cert213567331 (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨a.not3, a.not4, by simp⟩)

private theorem not5839 : ¬ 5839 ∣ 2*n :=
  a.reject 5839 5 [3, 4, 213567331] cert5839 (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨a.not3, a.not4, a.not213567331, by simp⟩)

private theorem not238639 : ¬ 238639 ∣ 2*n :=
  a.reject 238639 4 [3, 4] cert238639 (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨a.not3, a.not4, by simp⟩)

private theorem not3500201 : ¬ 3500201 ∣ 2*n :=
  a.reject 3500201 3 [3, 4, 238639] cert3500201 (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨a.not3, a.not4, a.not238639, by simp⟩)

private theorem not3664405207 : ¬ 3664405207 ∣ 2*n :=
  a.reject 3664405207 2 [3, 4] cert3664405207 (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨a.not3, a.not4, by simp⟩)

private theorem not43 : ¬ 43 ∣ 2*n :=
  a.reject 43 12 [3, 4, 5839, 3500201, 3664405207] cert43 (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨a.not3, a.not4, a.not5839, a.not3500201, a.not3664405207, by simp⟩)

private theorem not6294091 : ¬ 6294091 ∣ 2*n :=
  a.reject 6294091 3 [3, 4] cert6294091 (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨a.not3, a.not4, by simp⟩)

private theorem not2801 : ¬ 2801 ∣ 2*n :=
  a.reject 2801 6 [3, 4, 43, 6294091] cert2801 (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨a.not3, a.not4, a.not43, a.not6294091, by simp⟩)

private theorem not22406023 : ¬ 22406023 ∣ 2*n :=
  a.reject 22406023 3 [3, 4] cert22406023 (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨a.not3, a.not4, by simp⟩)

private theorem not11018941331 : ¬ 11018941331 ∣ 2*n :=
  a.reject 11018941331 2 [3, 4] cert11018941331 (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨a.not3, a.not4, by simp⟩)

private theorem not4733 : ¬ 4733 ∣ 2*n :=
  a.reject 4733 5 [3, 4, 22406023, 11018941331] cert4733 (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨a.not3, a.not4, a.not22406023, a.not11018941331, by simp⟩)

private theorem not125731 : ¬ 125731 ∣ 2*n :=
  a.reject 125731 4 [3, 4] cert125731 (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨a.not3, a.not4, by simp⟩)

private theorem not113990869481 : ¬ 113990869481 ∣ 2*n :=
  a.reject 113990869481 2 [3, 4] cert113990869481 (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨a.not3, a.not4, by simp⟩)

private theorem not14009 : ¬ 14009 ∣ 2*n :=
  a.reject 14009 5 [3, 4, 125731, 113990869481] cert14009 (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨a.not3, a.not4, a.not125731, a.not113990869481, by simp⟩)

private theorem not110563 : ¬ 110563 ∣ 2*n :=
  a.reject 110563 4 [3, 4] cert110563 (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨a.not3, a.not4, by simp⟩)

private theorem not16148168401 : ¬ 16148168401 ∣ 2*n :=
  a.reject 16148168401 2 [3, 4, 110563] cert16148168401 (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨a.not3, a.not4, a.not110563, by simp⟩)

private theorem not4534166740403 : ¬ 4534166740403 ∣ 2*n :=
  a.reject 4534166740403 2 [3, 4] cert4534166740403 (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨a.not3, a.not4, by simp⟩)

theorem not7 : ¬ 7 ∣ 2*n :=
  a.reject 7 22 [3, 4, 1123, 2801, 4733, 14009, 16148168401, 4534166740403] cert7 (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨a.not3, a.not4, a.not1123, a.not2801, a.not4733, a.not14009, a.not16148168401, a.not4534166740403, by simp⟩)

end Candidate
end Abundancy

namespace Abundancy
open ArithmeticFunction Finset SmallMultiperfect OMA.S_integral_abundancy_quotient_consecutive_integers
open scoped sigma

def permitted (p e : ℕ) : Prop :=
  ¬ 3 ∣ S p (e+1) ∧ ¬ 4 ∣ S p (e+1) ∧ ¬ 7 ∣ S p (e+1)

instance (p e : ℕ) : Decidable (permitted p e) := by unfold permitted; infer_instance

def suited (t p m : ℕ) : Prop :=
  if p = 2 ∨ p = 3 ∨ p = 7 then m = 0 else
    (∀ e ∈ range 5, permitted p e → dominates t p m e) ∧
    dominates t p m 5 ∧ (p*S p 6+1)^t ≤ (p*S p 6)^t*p

instance (t p m : ℕ) : Decidable (suited t p m) := by
  unfold suited
  infer_instance

lemma Candidate.best {n t p m : ℕ} (a : Candidate n) (hp : Nat.Prime p) (h : suited t p m) :
    dominates t p m (n.factorization p) := by
  unfold suited at h
  split_ifs at h with bad
  · have ne : ¬ p ∣ n := by
      rcases bad with rfl|rfl|rfl
      · exact a.odd
      · exact a.three
      · exact fun d => a.not7 (dvd_mul_of_dvd_right d 2)
    rw [h,Nat.factorization_eq_zero_of_not_dvd ne]
    exact le_rfl
  by_cases small : n.factorization p < 5
  · have d := a.part hp
    exact h.1 _ (mem_range.mpr small) ⟨fun h => a.not3 (h.trans d),
      fun h => a.not4 (h.trans d), fun h => a.not7 (h.trans d)⟩
  exact beyond hp.two_le h.2.1 h.2.2 (by omega)

def restrictedExp (p : ℕ) :=
  if p ∈ ([11,13,19,23] : List ℕ) then 4 else
  if p ∈ ([5,17,29,41,47] : List ℕ) then 2 else
  if p ∈ ([37,61,73] : List ℕ) then 1 else 0

set_option maxRecDepth 8192 in
theorem odd_certificate :
    (97+1)^416 ≤ (97:ℕ)^416*97 ∧
    (∀ p ∈ initial 97, suited 416 p (restrictedExp p)) ∧
    (sumValue (initial 97) restrictedExp)^416*B <
      2^416*(value (initial 97) restrictedExp)^(416+1) := by
  decide +kernel

theorem Candidate.false {n : ℕ} (a : Candidate n) : False := by
  obtain ⟨tail,check,bound⟩ := odd_certificate
  have cmp := cap_local a.pos (by decide : 2 ≤ 97) restrictedExp tail
    (fun p hp => a.best (mem_filter.mp hp).2 (check p hp))
  rw [a.perfect, mul_pow, mul_right_comm, pow_succ n 416, mul_comm (n^416), ← mul_assoc] at cmp
  have z := le_of_mul_le_mul_right cmp (pow_pos a.pos 416)
  exact bound.not_ge (z.trans (Nat.mul_le_mul_left _ a.ub))

theorem no_odd_perfect {n : ℕ} (hn : 0 < n) (upper : n ≤ B)
    (odd : ¬ 2 ∣ n) (three : ¬ 3 ∣ n) : σ 1 n ≠ 2*n :=
  fun perf => Candidate.false ⟨hn,upper,perf,odd,three⟩

end Abundancy


open ArithmeticFunction Abundancy
open scoped sigma

theorem OMA.solution : OMA.R_integral_abundancy_quotient_consecutive_integers_R1_H3_R1.H2 := by
  intro n hn h
  rcases Nat.even_or_odd n with he|ho
  · obtain ⟨k,prime,rfl⟩ := AdjacentPerfect.eq_two_pow_mul_prime_mersenne_of_even_perfect he
      ((Nat.perfect_iff_sum_divisors_eq_two_mul (by omega)).2 ((sigma_one_apply n) ▸ h))
    by_cases small : k ≤ 2
    · interval_cases k
      · norm_num [mersenne] at hn
      · exact .inl (by decide)
      · exact .inr (.inl (by decide))
    · exact .inr (.inr (.inl (dvd_mul_of_dvd_left
        (show 8 ∣ 2^k from pow_dvd_pow 2 (by omega : 3 ≤ k)) _)))
  · refine .inr (.inr (.inr ⟨ho,?_⟩))
    by_cases d : 3 ∣ n
    · exact .inl d
    right
    by_contra! hle
    rw [Nat.odd_iff] at ho
    exact no_odd_perfect (by omega) hle (by omega) d h
