import OMAReductions.R_integral_abundancy_quotient_consecutive_integers_R1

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

lemma residue_pow (k : ℕ) : 2^k%3 = 1 ∨ 2^k%3 = 2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ]
    omega

lemma ev {n : ℕ} (hn : 2 ≤ n) (he : Even n) (eq : σ 1 n = 2*n) :
    n = 6 ∨ (4 ∣ n ∧ n%3 = 1) := by
  obtain ⟨k, prime, rfl⟩ := eq_two_pow_mul_prime_mersenne_of_even_perfect he
    ((Nat.perfect_iff_sum_divisors_eq_two_mul (by omega)).2 ((sigma_one_apply n) ▸ eq))
  by_cases small : k ≤ 1
  · interval_cases k
    · norm_num [mersenne] at hn
    · left; decide
  have large : 4 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ k)
  have f : mersenne (k+1) = 2^k * 2 - 1 := by rw [mersenne, pow_succ]
  have rem : 2^k%3 = 1 := by
    rcases residue_pow k with h|h
    · exact h
    · have h3 : 3 ∣ mersenne (k+1) := by rw [f]; omega
      have := (Nat.dvd_prime prime).mp h3
      omega
  right
  refine ⟨dvd_mul_of_dvd_left (show 4 ∣ 2^k from pow_dvd_pow _ (by omega : 2 ≤ k)) _, ?_⟩
  have hm : mersenne (k+1)%3 = 1 := by rw [f]; omega
  rw [Nat.mul_mod, rem, hm]

end AdjacentPerfect

open ArithmeticFunction AdjacentPerfect OMA.R_integral_abundancy_quotient_consecutive_integers_R1
open scoped sigma

theorem OMA.solution : OMA.R_integral_abundancy_quotient_consecutive_integers_R1.H1 := by
  intro v hv left right
  rcases Nat.even_or_odd v with e|e
  · rcases ev hv e left with rfl|⟨_,mod⟩
    · exact (by decide +kernel : σ 1 (6+1) ≠ 2*(6+1)) right
    have d := three (n := v+1) (by omega) (by omega)
    rw [right] at d
    omega
  · have ee : Even (v+1) := by rw [Nat.even_iff]; rw [Nat.odd_iff] at e; omega
    rcases ev (by omega : 2 ≤ v+1) ee right with h|⟨dv,_⟩
    · have : v = 5 := by omega
      subst v
      exact (by decide +kernel : σ 1 5 ≠ 2*5) left
    have d := four (by omega : 0 < v) dv
    rw [left] at d
    omega
