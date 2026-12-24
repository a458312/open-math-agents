import OMAReductions.R_integral_abundancy_quotient_consecutive_integers_R1_H4_R1

namespace SmallMultiperfect
open ArithmeticFunction Finset
open scoped sigma

def factor (p : ℕ) : ℚ := p / ((p : ℚ) - 1)

lemma factor_pos {p : ℕ} (h : 2 ≤ p) : 0 < factor p := by
  have hp : (2 : ℚ) ≤ p := by exact_mod_cast h
  exact div_pos (by linarith) (by linarith)

lemma geom {p : ℕ} (h : Nat.Prime p) (e : ℕ) :
    (∑ k ∈ range (e + 1), (p : ℚ) ^ k) < factor p * (p : ℚ) ^ e := by
  have hp : (2 : ℚ) ≤ p := by exact_mod_cast h.two_le
  rw [geom_sum_eq (by linarith : (p : ℚ) ≠ 1), factor, div_mul_eq_mul_div,
    pow_succ', div_lt_div_iff_of_pos_right (by linarith : 0 < (p : ℚ) - 1)]
  linarith

lemma total {n : ℕ} (hn : 2 ≤ n) :
    ((σ 1 n : ℕ) : ℚ) < (∏ p ∈ n.primeFactors, factor p) * n := by
  have nz : n ≠ 0 := by omega
  have e := congrArg (Nat.cast : ℕ → ℚ) (Nat.sum_divisors nz)
  push_cast at e
  have t := congrArg (Nat.cast : ℕ → ℚ) (Nat.prod_primeFactors_pow_factorization nz)
  push_cast at t
  rw [sigma_one_apply, Nat.cast_sum, e]
  obtain ⟨q,hq⟩ := Nat.nonempty_primeFactors.mpr hn
  calc
    _ < ∏ p ∈ n.primeFactors, factor p * (p : ℚ) ^ n.factorization p := by
      refine Finset.prod_lt_prod ?_ (fun p hp => (geom (Nat.prime_of_mem_primeFactors hp) _).le)
        ⟨q,hq,geom (Nat.prime_of_mem_primeFactors hq) _⟩
      intro p hp
      exact sum_pos' (fun _ _ => by positivity) ⟨0, by simp, by simp⟩
    _ = _ := by rw [Finset.prod_mul_distrib, ← t]

def S (p t : ℕ) := ∑ i ∈ range t, p^i

lemma step (p t : ℕ) : S p (t+1) = p * S p t + 1 := geom_sum_succ

end SmallMultiperfect

namespace Abundancy
open ArithmeticFunction Finset SmallMultiperfect
open scoped sigma

def initial (h : ℕ) := (range h).filter Nat.Prime

lemma reduces {A B : Finset ℕ} {R : Type} [CommMonoidWithZero R] [PartialOrder R]
    [ZeroLEOneClass R] [PosMulMono R] [MulPosMono R] {f : ℕ → R} (ha : A.card ≤ B.card)
    (hc : ∀ p ∈ A, 0 ≤ f p) {c : R} (h1 : 1 ≤ c)
    (hA : ∀ p ∈ A \ B, f p ≤ c) (hB : ∀ p ∈ B \ A, c ≤ f p) :
    (∏ p ∈ A, f p) ≤ ∏ p ∈ B, f p := by
  have cc : 0 ≤ c := le_trans zero_le_one h1
  have b : (∏ p ∈ A \ B, f p) ≤ ∏ p ∈ B \ A, f p := by
    calc
      _ ≤ ∏ _p ∈ A \ B, c := prod_le_prod (fun p hp => hc p (mem_sdiff.mp hp).1) hA
      _ ≤ ∏ _p ∈ B \ A, c := by
        rw [prod_const,prod_const]
        exact pow_le_pow_right₀ h1 (card_sdiff_le_card_sdiff_iff.mpr ha)
      _ ≤ _ := prod_le_prod (fun _ _ => cc) hB
  have u : A \ (A ∩ B) = A \ B := by ext; simp
  have w : B \ (A ∩ B) = B \ A := by ext; simp
  rw [← prod_sdiff (show A ∩ B ⊆ A from inter_subset_left),
      ← prod_sdiff (show A ∩ B ⊆ B from inter_subset_right),u,w]
  exact mul_le_mul_of_nonneg_right b (prod_nonneg fun p hp => hc p (mem_inter.mp hp).1)

lemma antitone {p q : ℕ} (hp : 2 ≤ p) (le : p ≤ q) : factor q ≤ factor p := by
  have a : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have b : (p : ℚ) ≤ q := by exact_mod_cast le
  rw [factor,factor, div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

lemma first_primes {h n : ℕ} (hh : 2 ≤ h) (le : n.primeFactors.card ≤ (initial h).card) :
    (∏ p ∈ n.primeFactors, factor p) ≤ ∏ p ∈ initial h, factor p := by
  apply reduces le (fun p hp => (factor_pos (Nat.prime_of_mem_primeFactors hp).two_le).le)
    (c := factor h)
  · have a : (2 : ℚ) ≤ h := by exact_mod_cast hh
    rw [factor,le_div_iff₀ (by linarith)]
    linarith
  · intro p hp
    obtain ⟨x,y⟩ := mem_sdiff.mp hp
    exact antitone hh (le_of_not_gt fun h => y
      (mem_filter.mpr ⟨mem_range.mpr h,Nat.prime_of_mem_primeFactors x⟩))
  · intro p hp
    obtain ⟨x,y⟩ := mem_filter.mp (mem_sdiff.mp hp).1
    exact antitone y.two_le (mem_range.mp x).le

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

lemma peak {t p m : ℕ} (hp : 2 ≤ p) (ok : critical t p m) (e : ℕ) :
    dominates t p m e := by
  rcases le_total e m with h|h
  · exact ok.1 _ (mem_range.mpr (by omega))
  induction e, h using Nat.le_induction with
  | base => exact le_rfl
  | succ e h ih =>
    have stepup : S p (e+1+1)^t ≤ S p (e+1)^t*p^(t+1) := by
      have sub : S p (m+1) ≤ S p (e+1) :=
        sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => Nat.zero_le _)
      have pos : 0 < p*S p (m+1) := by rw [step]; positivity
      have lt := later (Nat.mul_le_mul_left p sub) pos le_rfl ok.2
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

lemma cap_value {t h n : ℕ} (hn : 0 < n) (hh : 2 ≤ h) (u : ℕ → ℕ)
    (large : (h+1)^t ≤ h^t*h)
    (small : ∀ p ∈ initial h, critical t p (u p)) :
    (σ 1 n)^t * (value (initial h) u)^(t+1) ≤
      (sumValue (initial h) u)^t * n^(t+1) := by
  let T := initial h
  let A := n.primeFactors ∪ T
  let m := fun p => if p ∈ T then u p else 0
  have cmp : ∀ p ∈ A, dominates t p (m p) (n.factorization p) := by
    intro p hp
    by_cases sm : p ∈ T
    · rw [show m p = u p from if_pos sm]
      exact peak (mem_filter.mp sm).2.two_le (small p sm) _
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

namespace Abundancy
open ArithmeticFunction Finset SmallMultiperfect
open scoped sigma

def opt81 (p : ℕ) :=
  if p = 2 then 11 else if p = 3 then 7 else if p = 5 then 4
  else if p ≤ 11 then 3 else if p ≤ 31 then 2 else 1

set_option maxRecDepth 16384 in
theorem critical81 : ∀ p ∈ initial 673, critical 4385 p (opt81 p) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem lower81 :
    7^4385*(sumValue (initial 673) opt81)^4385*(7*10^297) <
      81^4385*(value (initial 673) opt81)^(4385+1) := by
  decide +kernel

theorem general_lower {h t k d b n : ℕ} (u : ℕ → ℕ) (hh : 2 ≤ h)
    (tail : (h+1)^t ≤ h^t*h) (check : ∀ p ∈ initial h, critical t p (u p))
    (bound : d^t*(sumValue (initial h) u)^t*b < k^t*(value (initial h) u)^(t+1))
    (hn : 0 < n) (ab : k*n ≤ d*σ 1 n) : b < n := by
  have cmp := cap_value hn hh u tail check
  have eq := Nat.mul_le_mul_right ((value (initial h) u)^(t+1)) (Nat.pow_le_pow_left ab t)
  rw [mul_pow,mul_pow, mul_right_comm (k^t), mul_assoc (d^t)] at eq
  have left := eq.trans (Nat.mul_le_mul_left (d^t) cmp)
  rw [pow_succ n t,mul_comm (n^t),← mul_assoc,← mul_assoc] at left
  have tight := le_of_mul_le_mul_right left (by positivity : 0 < n^t)
  exact lt_of_mul_lt_mul_left (bound.trans_le tight) (Nat.zero_le _)

theorem large81 {n : ℕ} (hn : 0 < n) (ab : 81*n ≤ 7*σ 1 n) : 7*10^297 < n :=
  general_lower opt81 (by decide : 2 ≤ 673) (by decide +kernel)
    critical81 lower81 hn ab

set_option maxRecDepth 16384 in
lemma finite81 : (7 : ℚ)*(∏ p ∈ initial 641, factor p) ≤ 81 ∧
    (initial 641).card = 115 := by
  decide +kernel

theorem support81 {n : ℕ} (hn : 2 ≤ n) (ab : 81*n ≤ 7*σ 1 n) :
    116 ≤ n.primeFactors.card := by
  obtain ⟨le,t⟩ := finite81
  by_contra! h
  have b := first_primes (h := 641) (n := n) (by decide) (by omega)
  have f := (mul_le_mul_of_nonneg_left b (by norm_num : (0 : ℚ) ≤ 7)).trans le
  have lt := mul_lt_mul_of_pos_left (total hn) (by norm_num : (0 : ℚ) < 7)
  rw [← mul_assoc] at lt
  have up := lt.trans_le (mul_le_mul_of_nonneg_right f (Nat.cast_nonneg n))
  exact up.not_ge (by exact_mod_cast ab)

end Abundancy

theorem OMA.solution : OMA.R_integral_abundancy_quotient_consecutive_integers_R1_H4_R1.H1 := by
  intro n hn h
  exact ⟨Abundancy.large81 (by omega) h,Abundancy.support81 hn h⟩
