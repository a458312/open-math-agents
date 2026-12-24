import OMAReductions.R_integral_abundancy_quotient_consecutive_integers_R1

/-!
The small-support case of Carmichael's classification of multiperfect
numbers. Only the two values 120 and 672 can occur when the multiplier
is at least three. First use the strict Euler product estimate.
-/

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

def cap (A : Finset ℕ) : ℚ := (7/6 : ℚ)^(3 - A.card) * ∏ p ∈ A, factor p

lemma caps : ∀ A ∈ ({2,3,5} : Finset ℕ).powerset, cap A < 4 ∧
    (3 < cap A → 2 ∈ A ∧ 3 ∈ A) := by
  decide +kernel

lemma carry {A : Finset ℕ} (hp : ∀ p ∈ A, Nat.Prime p) (hc : A.card ≤ 3) :
    (∏ p ∈ A, factor p) ≤ cap (A ∩ {2,3,5}) := by
  let T := A ∩ {2,3,5}
  have sub : T ⊆ A := inter_subset_left
  have g : (∏ p ∈ A \ T, factor p) ≤ (7/6 : ℚ)^(3-T.card) := by
    calc
      _ ≤ ∏ _p ∈ A \ T, (7/6 : ℚ) := by
        refine prod_le_prod (fun p h => (factor_pos (hp p (mem_sdiff.mp h).1).two_le).le) ?_
        intro p h
        obtain ⟨ha, he⟩ := mem_sdiff.mp h
        have h7 : 7 ≤ p := by
          have pm := hp p ha
          simp [T,ha] at he
          by_contra! h
          interval_cases p <;> contradiction
        have hq : (7 : ℚ) ≤ p := by exact_mod_cast h7
        rw [factor, div_le_div_iff₀ (by linarith) (by norm_num)]
        linarith
      _ ≤ _ := by
        rw [prod_const, card_sdiff_of_subset sub]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
  rw [← prod_sdiff sub]
  exact mul_le_mul_of_nonneg_right g (prod_nonneg fun p h =>
    (factor_pos (hp p (sub h)).two_le).le)

lemma three_primes {n r : ℕ} (hn : 2 ≤ n) (hr : 3 ≤ r) (hc : n.primeFactors.card ≤ 3)
    (hs : σ 1 n = r*n) :
    r = 3 ∧ ∃ p : ℕ, Nat.Prime p ∧ 5 ≤ p ∧ n.primeFactors = {2,3,p} := by
  have b := total hn
  rw [hs, Nat.cast_mul] at b
  have bl := lt_of_mul_lt_mul_right b (Nat.cast_nonneg n)
  have th : (3 : ℚ) ≤ r := by exact_mod_cast hr
  have up := bl.trans_le (carry (fun _ hp => Nat.prime_of_mem_primeFactors hp) hc)
  obtain ⟨c,h⟩ := caps _ (mem_powerset.mpr (inter_subset_right (s₁ := n.primeFactors)))
  have b4 : r < 4 := by exact_mod_cast up.trans c
  obtain ⟨e2,e3⟩ := h (th.trans_lt up)
  have a2 := (mem_inter.mp e2).1
  have a3 := (mem_inter.mp e3).1
  have ex : ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ 3 := by
    by_contra! he
    have eq : n.primeFactors = {2,3} := by
      ext p
      simp only [mem_insert, mem_singleton]
      exact ⟨fun hp => or_iff_not_imp_left.mpr (he p hp), by rintro (rfl|rfl) <;> assumption⟩
    rw [eq] at bl
    norm_num [factor] at bl
    linarith
  obtain ⟨p,hp,p2,p3⟩ := ex
  have pr := Nat.prime_of_mem_primeFactors hp
  have lo : 5 ≤ p := by
    by_contra! h
    interval_cases p <;> contradiction
  refine ⟨by omega,p,pr,lo,Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
  · intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  · simpa [Ne.symm p2, Ne.symm p3] using hc

def S (p t : ℕ) := ∑ i ∈ range t, p^i

lemma step (p t : ℕ) : S p (t+1) = p * S p t + 1 := geom_sum_succ

lemma closed {p : ℕ} (h : 2 ≤ p) (t : ℕ) :
    S p t * (p-1) + 1 = p^t := by
  simpa only [S, Nat.sub_add_cancel (by omega : 1 ≤ p)] using geom_sum_mul_add (p-1) t

lemma lengths {p t u : ℕ} (hp : 2 ≤ p) (h : u ∣ t) : S p u ∣ S p t := by
  apply Nat.dvd_of_mul_dvd_mul_right (show 0 < p-1 by omega)
  rw [S,S,geom_sum_mul_of_one_le (by omega : 1 ≤ p),
    geom_sum_mul_of_one_le (by omega : 1 ≤ p)]
  exact Nat.pow_sub_one_dvd_pow_sub_one p h

lemma mod_one {p k : ℕ} (h : p ≡ 1 [MOD k]) (t : ℕ) : S p t ≡ t [MOD k] := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [step]
    simpa using (h.mul ih).add_right 1

lemma mod_minus {p k : ℕ} (h : p^2 ≡ 1 [MOD k]) (m : ℕ) : p^(2*m+1) ≡ p [MOD k] := by
  rw [pow_succ, pow_mul]
  simpa using (h.pow m).mul_right p

lemma no_common {p : ℕ} (hp : Nat.Prime p) (t : ℕ) : (S p (t+1)).Coprime p := by
  rw [step, Nat.coprime_comm, hp.coprime_iff_not_dvd]
  intro d
  exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_mul_right p (S p t))).mp d)

lemma odd_power {p a b t : ℕ} (ho : p%2 = 1) (ht : t%2 = 1)
    (hd : S p t ∣ 2^a * 3^b) : ∃ k, S p t = 3^k := by
  have hh := mod_one (show p ≡ 1 [MOD 2] from ho) t
  change S p t % 2 = t % 2 at hh
  have co : (S p t).Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm
  obtain ⟨k,_,eq⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp
    ((co.pow_right a).dvd_of_dvd_mul_left hd)
  exact ⟨k,eq⟩

lemma odd_length {p a b t : ℕ} (hp : 5 ≤ p) (ho : p%2 = 1)
    (ht : t%2 = 1) (hd : S p t ∣ 2^a * 3^b) : t = 1 := by
  by_contra ht1
  obtain ⟨k,eq⟩ := odd_power ho ht hd
  have high : 1 < S p t := by
    obtain ⟨u,rfl⟩ : ∃ u, t = u+1+1 := ⟨t-2,by omega⟩
    rw [step,step]
    have : 0 < p * (p * S p u + 1) := by positivity
    omega
  have kn : k ≠ 0 := by intro e; rw [e,pow_zero] at eq; omega
  have d3 : 3 ∣ S p t := by rw [eq]; exact dvd_pow_self 3 kn
  have p1 : p%3 = 1 := by
    have d := dvd_mul_of_dvd_left d3 (p-1)
    have cc := closed (by omega : 2 ≤ p) t
    have v : p^t%3 = 1 := by omega
    obtain ⟨u,eu⟩ : ∃ u, t = 2*u+1 := ⟨t/2, by omega⟩
    by_cases hz : 3 ∣ p
    · have dd := dvd_pow hz (by omega : t ≠ 0)
      omega
    have pp : p^2 ≡ 1 [MOD 3] := by
      change p^2%3 = 1%3
      rw [Nat.pow_mod]
      rcases (by omega : p%3 = 1 ∨ p%3 = 2) with h | h <;> rw [h]
    rw [eu] at v
    exact (mod_minus pp u).symm.trans (show p^(2*u+1) ≡ 1 [MOD 3] from v)
  have st := mod_one (show p ≡ 1 [MOD 3] from p1) t
  change S p t % 3 = t % 3 at st
  have st3 := lengths (by omega : 2 ≤ p) (by omega : 3 ∣ t)
  obtain ⟨j,hj⟩ := odd_power ho (by decide : 3%2 = 1) (st3.trans hd)
  have f : S p 3 = p^2+p+1 := by norm_num [S, sum_range_succ]; ring
  have j2 : 2 ≤ j := by
    by_contra! h
    interval_cases j <;> norm_num at hj <;> nlinarith
  have nine : 9 ∣ S p 3 := hj.symm ▸ (show 3^2 ∣ 3^j from pow_dvd_pow 3 j2)
  obtain ⟨x,hx⟩ : ∃ x, p = 3*x+1 := ⟨p/3, by omega⟩
  have z : S p 3 = 9*(x^2+x)+3 := by rw [f,hx]; ring
  omega

lemma four_length {p a b : ℕ} (hp : 5 ≤ p) (ho : p%2 = 1) :
    ¬ S p 4 ∣ 2^a * 3^b := by
  intro hd
  have f : S p 4 = (p^2+1)*(p+1) := by norm_num [S, sum_range_succ]; ring
  have d : p^2+1 ∣ 2^a * 3^b := (dvd_of_mul_right_dvd (f ▸ hd))
  have g : ¬ 3 ∣ p^2+1 := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod]
    have h := Nat.mod_lt p (by decide : 0 < 3)
    interval_cases p%3 <;> decide
  have co := (Nat.prime_three.coprime_iff_not_dvd.mpr g).symm.pow_right b
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (co.dvd_of_dvd_mul_right d)
  have j2 : 2 ≤ j := by
    by_contra! h
    interval_cases j <;> norm_num at hj <;> nlinarith
  have four : 4 ∣ p^2+1 := by rw [hj]; exact pow_dvd_pow 2 j2
  obtain ⟨x,hx⟩ : ∃ x, p = 2*x+1 := ⟨p/2, by omega⟩
  have z : p^2+1 = 4*(x^2+x)+2 := by rw [hx]; ring
  omega

lemma length_two {p a b t : ℕ} (hp : 5 ≤ p) (ho : p%2 = 1)
    (ht : 2 ≤ t) (hd : S p t ∣ 2^a * 3^b) : t = 2 := by
  by_cases odd : t%2 = 1
  · have := odd_length hp ho odd hd
    omega
  by_cases four : 4 ∣ t
  · exact (four_length hp ho ((lengths (by omega) four).trans hd)).elim
  have := odd_length hp ho (by omega : (t/2)%2 = 1)
    ((lengths (by omega) (by exact ⟨2,by omega⟩ : t/2 ∣ t)).trans hd)
  omega

lemma right_prime {a b c p : ℕ} (hp : Nat.Prime p) (lo : 5 ≤ p)
    (hc : 1 ≤ c) (eq : S 2 (a+1)*S 3 (b+1)*S p (c+1) = 2^a*3^(b+1)*p^c) : c = 1 := by
  have d : S p (c+1) ∣ 2^a*3^(b+1)*p^c := by rw [← eq]; exact dvd_mul_left _ _
  have odd := hp.eq_two_or_odd.resolve_left (by omega)
  have := length_two lo odd (by omega : 2 ≤ c+1)
    (((no_common hp c).pow_right c).dvd_of_dvd_mul_right d)
  omega

lemma factorize {n p : ℕ} (hn : 2 ≤ n) (hp : 5 ≤ p)
    (he : n.primeFactors = {2,3,p}) (hs : σ 1 n = 3*n) :
    ∃ a b c : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧
      n = 2^a*3^b*p^c ∧ S 2 (a+1)*S 3 (b+1)*S p (c+1) = 2^a*3^(b+1)*p^c := by
  have nz : n ≠ 0 := by omega
  have pos : ∀ q ∈ ({2,3,p} : Finset ℕ), 0 < n.factorization q := by
    intro q hq
    rw [← he] at hq
    obtain ⟨pq,dq,_⟩ := Nat.mem_primeFactors.mp hq
    exact pq.factorization_pos_of_dvd nz dq
  refine ⟨_,_,_,pos 2 (by simp),pos 3 (by simp),pos p (by simp),?_⟩
  have p2 : 2 ≠ p := by omega
  have p3 : 3 ≠ p := by omega
  have e := Nat.prod_primeFactors_pow_factorization nz
  rw [sigma_one_apply, Nat.sum_divisors nz] at hs
  rw [he,prod_insert (by simp [p2]),prod_insert (by simp [p3]),prod_singleton,← mul_assoc] at e hs
  refine ⟨e,?_⟩
  calc
    _ = 3*n := hs
    _ = _ := by
      conv => lhs; rw [e]
      rw [pow_succ]
      ring

lemma powers_three (j : ℕ) : 3^j%8 = 1 ∨ 3^j%8 = 3 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [pow_succ]
    omega

lemma mersenne_factor {a b p : ℕ} (ha : 2 ≤ a) (hp : Nat.Prime p)
    (div : S 2 (a+1) ∣ 2^a * 3^(b+1) * p) : p ∣ S 2 (a+1) := by
  have co := (no_common Nat.prime_two a).pow_right a
  rw [mul_assoc] at div
  have dv := co.dvd_of_dvd_mul_left div
  by_contra h
  have dp := (hp.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_right dv
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp dp
  have e := closed (by decide : 2 ≤ 2) (a+1)
  have f : 8 ∣ 2^(a+1) := pow_dvd_pow 2 (by omega : 3 ≤ a+1)
  have t := powers_three j
  omega

lemma power_two_neighbors {x l : ℕ} (hx : 3 ≤ x)
    (h : (x-1)*(x+1) = 2^l) : x = 3 := by
  have d1 : x-1 ∣ 2^l := by rw [← h]; exact dvd_mul_right _ _
  have d2 : x+1 ∣ 2^l := by rw [← h]; exact dvd_mul_left _ _
  obtain ⟨i,_,e⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp d1
  obtain ⟨j,_,f⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp d2
  have ij : i ≤ j := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hh.le
    omega
  have d : x-1 ∣ (x-1)+2 := by
    rw [show x-1+2 = x+1 by omega, e, f]
    exact pow_dvd_pow _ ij
  have := Nat.le_of_dvd (by decide : 0 < 2) ((Nat.dvd_add_right dvd_rfl).mp d)
  omega

lemma power_two_sum {a b : ℕ} (hb : 1 ≤ b) (hd : S 3 (b+1) ∣ 2^a) : b = 1 := by
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  have e : 2^(j+1)+1 = 3^(b+1) := by
    rw [pow_succ,← hj]
    exact closed (by decide : 2 ≤ 3) _
  have j1 : 1 ≤ j := by
    have up := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 2 ≤ b+1)
    by_contra! h
    rw [show j = 0 by omega] at e
    omega
  have f : 4 ∣ 2^(j+1) := pow_dvd_pow 2 (by omega : 2 ≤ j+1)
  obtain ⟨u,eu⟩ : ∃ u, b+1 = 2*u := by
    by_cases h : (b+1)%2 = 1
    · obtain ⟨m,hm⟩ : ∃ m, b+1 = 2*m+1 := ⟨(b+1)/2,by omega⟩
      have z := mod_minus (by decide : 3^2 ≡ 1 [MOD 4]) m
      change 3^(2*m+1)%4 = 3%4 at z
      rw [hm] at e
      omega
    exact ⟨(b+1)/2,by omega⟩
  have pos : 3 ≤ 3^u := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 1 ≤ u)
  rw [eu,mul_comm 2,pow_mul] at e
  have prod : (3^u-1)*(3^u+1) = 2^(j+1) := by
    rw [Nat.sub_mul,one_mul]
    have hh : 3^u*(3^u+1) = 2^(j+1)+1+3^u := by nlinarith
    omega
  have x := power_two_neighbors pos prod
  by_contra h
  have := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 2 ≤ u)
  omega

lemma middle {a b p : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hp : Nat.Prime p) (lo : 5 ≤ p)
    (eq : S 2 (a+1)*S 3 (b+1)*(p+1) = 2^a*3^(b+1)*p) : b = 1 := by
  have ha2 : 2 ≤ a := by
    by_contra! h
    rw [show a = 1 by omega, show S 2 (1+1) = 3 by decide] at eq
    have e := closed (by decide : 2 ≤ 3) (b+1)
    norm_num at eq e
    rw [← e] at eq
    nlinarith [Nat.mul_le_mul_right (S 3 (b+1)) lo]
  have div : S 2 (a+1) ∣ 2^a*3^(b+1)*p := by
    rw [← eq, mul_assoc]
    exact dvd_mul_right _ _
  obtain ⟨m,hm⟩ := mersenne_factor ha2 hp div
  have t : S 3 (b+1) ∣ 2^a*3^(b+1) := by
    apply Nat.dvd_of_mul_dvd_mul_right hp.pos
    rw [← eq,hm]
    exact ⟨m*(p+1), by ring⟩
  exact power_two_sum hb
    (((no_common Nat.prime_three b).pow_right (b+1)).dvd_of_dvd_mul_right t)

lemma final_pair {a p : ℕ} (hp : Nat.Prime p) (lo : 5 ≤ p)
    (eq : S 2 (a+1)*S 3 (1+1)*(p+1) = 2^a*3^(1+1)*p) :
    2^a*3*p = 120 ∨ 2^a*3*p = 672 := by
  have e : S 2 (a+1)+1 = 2^a*2 := by
    simpa only [show 2-1 = 1 by rfl, mul_one, pow_succ] using closed (by decide : 2 ≤ 2) (a+1)
  rw [show S 3 (1+1) = 4 by decide] at eq
  norm_num at eq
  have g : (2^a+4)*p + 4 = 8*2^a := by
    have ep : (S 2 (a+1)+1)*p = 2^a*2*p := congrArg (fun x => x*p) e
    nlinarith
  have hi : p < 8 := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_left (2^a+4) h]
  interval_cases p
  · left; omega
  · contradiction
  · right; omega

theorem classify : OMA.R_integral_abundancy_quotient_consecutive_integers_R1.H2 := by
  intro n r hn hr hc hs
  obtain ⟨rfl,p,hp,lo,he⟩ := three_primes hn hr hc hs
  obtain ⟨a,b,c,ha,hb,hc,e,eq⟩ := factorize hn lo he hs
  have ec := right_prime hp lo hc eq
  subst c
  rw [pow_one] at e eq
  rw [show S p (1+1) = p+1 from geom_sum_two] at eq
  have eb := middle ha hb hp lo eq
  subst b
  rw [pow_one] at e
  exact ⟨rfl,e.symm ▸ final_pair hp lo eq⟩

end SmallMultiperfect

theorem OMA.solution : OMA.R_integral_abundancy_quotient_consecutive_integers_R1.H2 := SmallMultiperfect.classify
