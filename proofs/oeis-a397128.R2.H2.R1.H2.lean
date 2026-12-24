import OMAReductions.R_oeis_a397128_R2_H2_R1

-- Credit: @a458312
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/167262
-- Source: https://oeis.org/A397128

/-!
A uniform O(X / log X) estimate for any family of integers greater
than one satisfying the restriction on its prime supports.
Group by support, bound every prime of a support of multiplicity k by
16 X / k², then use Sauer-Shelah on the kth level. Chebyshev and two
convergent series control the sum over levels. The argument is independent
of the sequence and has no implicit bound on prime support size.
-/

namespace ThinPrimeSets
open Finset Filter
noncomputable section
open scoped Classical

abbrev F (m : ℕ) := m.primeFactors

/-- No set of two or more primes is shattered. -/
def Thin (A : Finset ℕ) : Prop :=
  ∀ V : Finset ℕ, 2 ≤ V.card → (∀ p ∈ V, Nat.Prime p) →
    ¬ ∀ B ⊆ V, ∃ m ∈ A, F m ∩ V = B

variable {A U : Finset ℕ} {G : Finset (Finset ℕ)}

lemma small_trace (ha : Thin A) (sub : ∀ T ∈ G, T ⊆ U)
    (covers : ∀ T ∈ G, T ∈ A.image F)
    {B : Finset ℕ} (h : G.Shatters B) : B ⊆ U ∧ B.card ≤ 1 := by
  obtain ⟨X,hx,bx⟩ := h.exists_superset
  refine ⟨bx.trans (sub X hx),?_⟩
  by_contra! h₂
  have hp : ∀ p ∈ B, Nat.Prime p := by
    obtain ⟨m,_,rfl⟩ := mem_image.mp (covers X hx)
    exact fun p hp => Nat.prime_of_mem_primeFactors (bx hp)
  apply ha B (by omega) hp
  intro T ht
  obtain ⟨Z,hz,et⟩ := h ht
  obtain ⟨m,hm,rfl⟩ := mem_image.mp (covers Z hz)
  exact ⟨m,hm,(inter_comm _ _).trans et⟩

lemma count_supports (ha : Thin A) (subsets : ∀ T ∈ G, T ⊆ U)
    (covers : ∀ T ∈ G, T ∈ A.image F) : G.card ≤ U.card + 1 := by
  let L : Finset (Finset ℕ) := U.image fun p => {p}
  have sub : G.shatterer ⊆ insert ∅ L := by
    intro B hB
    obtain ⟨bu,bc⟩ := small_trace ha subsets covers (mem_shatterer.mp hB)
    by_cases h : B.card = 0
    · exact mem_insert.mpr (.inl (card_eq_zero.mp h))
    obtain ⟨p,rfl⟩ := card_eq_one.mp (show B.card = 1 by omega)
    exact mem_insert.mpr (.inr (mem_image.mpr ⟨p,singleton_subset_iff.mp bu,rfl⟩))
  exact (card_le_card_shatterer G).trans ((card_le_card sub).trans
    ((card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1)))


variable {T : Finset ℕ} {m X p k : ℕ}

lemma radical_split (hs : 0 < m) (he : F m = T) (h : m ≤ X) :
    ∃ B ∈ T.powerset, ∃ d ∈ Icc 1 (Nat.sqrt (X / T.prod id)),
      m = T.prod id * (d ^ 2 * B.prod id) := by
  have div : T.prod id ∣ m := by rw [← he]; exact Nat.prod_primeFactors_dvd m
  obtain ⟨n,hn⟩ := div
  obtain ⟨b,d,eq,sf⟩ := Nat.sq_mul_squarefree n
  have em : m = T.prod id * (d ^ 2 * b) := by rw [eq,← hn]
  have db : b ∣ m := by rw [em]; exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have sub : F b ⊆ T := by
    rw [← he]
    intro q hq
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq,
      (Nat.dvd_of_mem_primeFactors hq).trans db,hs.ne'⟩
  have dp : 0 < d := by by_contra! h₁; simp [show d = 0 by omega] at em; omega
  have bp : 0 < b := Nat.pos_of_dvd_of_pos db hs
  have tp : 0 < T.prod id := Nat.pos_of_dvd_of_pos ⟨n,hn⟩ hs
  refine ⟨F b,mem_powerset.mpr sub,d,mem_Icc.mpr ⟨dp,?_⟩,?_⟩
  · rw [Nat.le_sqrt, Nat.le_div_iff_mul_le tp,mul_comm]
    refine le_trans ?_ h
    rw [em,sq]
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ bp)
  · have hb : (F b).prod id = b := Nat.prod_primeFactors_of_squarefree sf
    rw [hb]
    exact em

lemma fixed_support (s : ∀ m ∈ A, 0 < m ∧ F m = T ∧ m ≤ X) :
    A.card ≤ 2 ^ T.card * Nat.sqrt (X / T.prod id) := by
  let L := Icc 1 (Nat.sqrt (X / T.prod id))
  let g : Finset ℕ × ℕ → ℕ := fun x => T.prod id * (x.2 ^ 2 * x.1.prod id)
  have incl : A ⊆ (T.powerset ×ˢ L).image g := by
    intro m hm
    obtain ⟨pos,e,h⟩ := s m hm
    obtain ⟨B,hB,d,hd,em⟩ := radical_split pos e h
    exact mem_image.mpr ⟨(B,d),mem_product.mpr ⟨hB,hd⟩,em.symm⟩
  refine (card_le_card incl).trans (card_image_le.trans ?_)
  rw [card_product,card_powerset]
  simp [L,Nat.card_Icc]

lemma radical_loss (pr : ∀ q ∈ T, Nat.Prime q) :
    4 ^ T.card ≤ 4 * T.prod id := by
  let f : ℕ → ℕ := fun q => if q ∈ ({2,3} : Finset ℕ) then 2 else 1
  have each (q : ℕ) (hq : q ∈ T) : 4 ≤ f q * id q := by
    have := (pr _ hq).two_le
    simp only [f,mem_insert,mem_singleton,id_eq]
    split <;> omega
  have le : T.prod f ≤ 4 := by
    have sub : T ∩ {2,3} ⊆ ({2,3} : Finset ℕ) := inter_subset_right
    calc
      T.prod f = ∏ q ∈ T ∩ {2,3}, (2:ℕ) := by
        rw [← filter_mem_eq_inter,prod_filter]
      _ = 2 ^ (T ∩ {2,3}).card := prod_const _
      _ ≤ 2 ^ ({2,3} : Finset ℕ).card := Nat.pow_le_pow_right (by decide) (card_le_card sub)
      _ = 4 := by decide
  calc
    _ = ∏ _q ∈ T, 4 := (prod_const _).symm
    _ ≤ ∏ q ∈ T, f q * id q := prod_le_prod' each
    _ = T.prod f * T.prod id := prod_mul_distrib
    _ ≤ 4 * T.prod id := Nat.mul_le_mul_right _ le

/-- An exact support occurring k times up to X cannot contain
a prime larger than 16 X / k². -/
theorem rank_bound (s : ∀ m ∈ A, 0 < m ∧ F m = T ∧ m ≤ X)
    (pr : ∀ q ∈ T, Nat.Prime q) (hp : p ∈ T) : A.card ^ 2 * p ≤ 16 * X := by
  let D := T.prod id
  let z := Nat.sqrt (X / D)
  have bd := radical_loss (T:=T.erase p) (fun q h => pr q (mem_of_mem_erase h))
  have loss : 4 ^ T.card * p ≤ 16 * D := by
    have hc : T.card = (T.erase p).card + 1 := (card_erase_add_one hp).symm
    have hD : p * (T.erase p).prod id = D := mul_prod_erase _ id hp
    rw [hc,pow_succ,← hD]
    calc
      _ ≤ 4 * (T.erase p).prod id * 4 * p :=
        Nat.mul_le_mul_right p (Nat.mul_le_mul_right 4 bd)
      _ = _ := by ring
  have zz : z ^ 2 * D ≤ X := by
    rw [sq]
    exact (Nat.mul_le_mul_right _ (Nat.sqrt_le _)).trans (Nat.div_mul_le_self X D)
  calc
    _ ≤ (2 ^ T.card * z) ^ 2 * p :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (fixed_support s) _)
    _ = z ^ 2 * (4 ^ T.card * p) := by
      rw [mul_pow,← pow_mul,Nat.mul_comm T.card 2,pow_mul,show (2:ℕ)^2=4 by decide]
      ring
    _ ≤ z ^ 2 * (16 * D) := Nat.mul_le_mul_left _ loss
    _ = 16 * (z ^ 2 * D) := by ring
    _ ≤ 16 * X := Nat.mul_le_mul_left _ zz

def masses (A : Finset ℕ) (T : Finset ℕ) : ℕ := (A.filter fun m => F m = T).card
def level (A : Finset ℕ) (k : ℕ) := (A.image F).filter fun T => k ≤ masses A T

lemma in_family (s : ∀ m ∈ A, 1 < m ∧ m ≤ X) (h : T ∈ A.image F) :
    T.Nonempty ∧ ∀ p ∈ T, Nat.Prime p := by
  obtain ⟨m,hm,rfl⟩ := mem_image.mp h
  obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd (s m hm).1.ne'
  exact ⟨⟨p,Nat.mem_primeFactors.mpr ⟨hp,pd,by have := (s m hm).1; omega⟩⟩,
    fun _ h => Nat.prime_of_mem_primeFactors h⟩

lemma le_level (ha : Thin A) (s : ∀ m ∈ A, 1 < m ∧ m ≤ X)
    (hk : 0 < k) : (level A k).card ≤ Nat.primeCounting (16 * X / k^2) + 1 := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  apply count_supports ha
  · intro T ht p hp
    obtain ⟨inF,ge⟩ := mem_filter.mp ht
    have pr := (in_family s inF).2
    have hA : ∀ m ∈ A.filter (fun m => F m = T), 0 < m ∧ F m = T ∧ m ≤ X := by
      intro m hm
      obtain ⟨ma,em⟩ := mem_filter.mp hm
      exact ⟨(Nat.zero_lt_one.trans (s m ma).1),em,(s m ma).2⟩
    have le : k ^ 2 * p ≤ 16 * X :=
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ge 2)).trans (rank_bound hA pr hp)
    rw [Nat.mem_primesLE]
    exact ⟨(Nat.le_div_iff_mul_le (pow_pos hk 2)).mpr (by rwa [mul_comm]),pr p hp⟩
  · exact fun T ht => (mem_filter.mp ht).1

lemma level_vanish (s : ∀ m ∈ A, 1 < m ∧ m ≤ X)
    (big : 16 * X < k^2) : level A k = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr ?_
  intro T ht
  obtain ⟨inF,ge⟩ := mem_filter.mp ht
  have ht := in_family s inF
  obtain ⟨p,hp⟩ := ht.1
  have hA : ∀ m ∈ A.filter (fun m => F m = T), 0 < m ∧ F m = T ∧ m ≤ X := by
    intro m hm
    obtain ⟨ma,em⟩ := mem_filter.mp hm
    exact ⟨(Nat.zero_lt_one.trans (s m ma).1),em,(s m ma).2⟩
  have le : k ^ 2 * p ≤ 16 * X :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ge 2)).trans (rank_bound hA ht.2 hp)
  exact big.not_ge ((Nat.le_mul_of_pos_right _ (ht.2 _ hp).pos).trans le)

lemma layers (A : Finset ℕ) :
    A.card = ∑ k ∈ Icc 1 A.card, (level A k).card := by
  have eq (T : Finset ℕ) : masses A T = ∑ k ∈ Icc 1 A.card, if k ≤ masses A T then 1 else 0 := by
    have le : masses A T ≤ A.card := card_filter_le _ _
    have fl : (Icc 1 A.card).filter (fun k => k ≤ masses A T) = Icc 1 (masses A T) := by
      ext k
      simp only [mem_filter,mem_Icc]
      omega
    rw [← sum_filter,fl,sum_const,smul_eq_mul,mul_one,Nat.card_Icc]
    omega
  calc
    _ = ∑ T ∈ A.image F, masses A T :=
      card_eq_sum_card_fiberwise (f:=F) (fun x hx => mem_image.mpr ⟨x,hx,rfl⟩)
    _ = ∑ T ∈ A.image F, ∑ k ∈ Icc 1 A.card, if k ≤ masses A T then 1 else 0 :=
      sum_congr rfl fun T _ => eq T
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl ?_
      intro k _
      rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
      rfl

open Real

def countPlus (x : ℝ) : ℝ := (Nat.primeCounting ⌊x⌋₊ : ℝ) + 1

lemma trivial_count {x : ℝ} (hx : 1 ≤ x) : countPlus x ≤ 3 * x := by
  have cmp (n : ℕ) : Nat.primeCounting n ≤ n + 1 := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    have h : n.primesLE ⊆ range (n+1) :=
      fun q hq => mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.mem_primesLE.mp hq).1)
    exact (card_le_card h).trans_eq (card_range _)
  have bd : (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (⌊x⌋₊ : ℝ) + 1 := by exact_mod_cast cmp ⌊x⌋₊
  unfold countPlus
  linarith [Nat.floor_le (by linarith : 0 ≤ x)]

lemma uniform_prime_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → countPlus x * log x ≤ C * x := by
  obtain ⟨R,hR⟩ := eventually_atTop.1
    (Chebyshev.eventually_primeCounting_le (show (0:ℝ) < 1 by norm_num))
  have pos : 0 < log 4 := log_pos (by norm_num)
  refine ⟨log 4 + 2 + 3 * |R|,by positivity,?_⟩
  intro x hx
  have xn : 0 ≤ x := by linarith
  have lx : log x ≤ x := by linarith [log_le_sub_one_of_pos (show 0 < x by linarith)]
  by_cases small : x ≤ max 1 R
  · rcases le_max_iff.mp small with h|h
    · rw [show x=1 by linarith,log_one]
      simpa only [mul_zero,mul_one] using (show 0 ≤ log 4 + 2 + 3 * |R| by positivity)
    have ll : log x ≤ |R| := lx.trans (h.trans (le_abs_self _))
    exact (mul_le_mul (trivial_count hx) ll (log_nonneg hx) (by positivity)).trans (by
      nlinarith [mul_nonneg pos.le xn])
  · have xg := lt_of_not_ge small
    have big := (le_max_left 1 R).trans_lt xg
    have prime := (le_div_iff₀ (log_pos big)).mp (hR x ((le_max_right 1 R).trans xg.le))
    unfold countPlus
    nlinarith [mul_nonneg (abs_nonneg R) xn]

def weight (C : ℝ) (k : ℕ) : ℝ :=
  C * (1 / (k:ℝ) ^ 2) + 12 * (1 / (k:ℝ) ^ (3/2:ℝ))

lemma weight_sum (C : ℝ) : Summable (weight C) := by
  have s : Summable (fun k : ℕ => 1 / (k:ℝ) ^ 2) := by
    simp
  exact (s.mul_left C).add ((Real.summable_one_div_nat_rpow.mpr
    (by norm_num : (1:ℝ) < 3/2)).mul_left 12)

open Real

variable {C x : ℝ}

lemma weight_identity (hk : 0 < k) :
    (x / (k:ℝ)^2) * (C + 12 * (k:ℝ)^(1/2:ℝ)) = x * weight C k := by
  have kp : 0 < (k:ℝ) := by exact_mod_cast hk
  have h : (k:ℝ)^(3/2:ℝ) * (k:ℝ)^(1/2:ℝ) = (k:ℝ)^2 := by
    rw [← Real.rpow_add kp]
    norm_num
  have q : 0 < (k:ℝ)^(3/2:ℝ) := by positivity
  unfold weight
  field_simp
  nlinarith only [congrArg (fun y : ℝ => 12 * x * y) h]

lemma weight_estimate (bound : ∀ t : ℝ, 1 ≤ t → countPlus t * log t ≤ C * t)
    (hk : 0 < k) (hx : 0 < X) (fit : k^2 ≤ 16 * X) :
    countPlus (16 * (X:ℝ) / (k:ℝ)^2) * log X ≤ 16 * (X:ℝ) * weight C k := by
  let y := 16 * (X:ℝ) / (k:ℝ)^2
  have kp : 0 < (k:ℝ) := by exact_mod_cast hk
  have xp : 0 < (X:ℝ) := by exact_mod_cast hx
  have yb : 1 ≤ y := (one_le_div (by positivity : 0 < (k:ℝ)^2)).mpr (by exact_mod_cast fit)
  have yp : 0 < y := by linarith
  have cp : 0 ≤ countPlus y := by unfold countPlus; positivity
  have ll : log X ≤ log y + 2 * log k := by
    have eq : y * (k:ℝ)^2 = 16 * (X:ℝ) := div_mul_cancel₀ _ (by positivity)
    have h := Real.log_le_log xp (show (X:ℝ) ≤ y * (k:ℝ)^2 by rw [eq]; linarith)
    rw [Real.log_mul yp.ne' (by positivity),Real.log_pow] at h
    norm_num at h
    exact h
  have kl : log k ≤ 2 * (k:ℝ)^(1/2:ℝ) := by
    linarith [Real.log_le_rpow_div kp.le (show (0:ℝ) < 1 / 2 by norm_num)]
  calc
    _ ≤ countPlus y * (log y + 2 * log k) := mul_le_mul_of_nonneg_left ll cp
    _ ≤ C * y + 3 * y * (2 * (2 * (k:ℝ)^(1/2:ℝ))) := by
      rw [mul_add]
      refine add_le_add (bound y yb) ?_
      exact mul_le_mul (trivial_count yb) (by linarith) (mul_nonneg (by norm_num)
        (log_nonneg (by exact_mod_cast hk : (1:ℝ) ≤ k))) (by positivity)
    _ = y * (C + 12 * (k:ℝ)^(1/2:ℝ)) := by ring
    _ = _ := weight_identity hk

lemma levels_weighted (ha : Thin A) (s : ∀ m ∈ A, 1 < m ∧ m ≤ X)
    (cp : 0 < C) (bound : ∀ t : ℝ, 1 ≤ t → countPlus t * log t ≤ C * t)
    (hk : 0 < k) (hx : 0 < X) :
    ((level A k).card : ℝ) * log X ≤ 16 * (X:ℝ) * weight C k := by
  by_cases fit : k^2 ≤ 16 * X
  · have le : ((level A k).card : ℝ) ≤ countPlus (16 * (X:ℝ) / (k:ℝ)^2) := by
      have floor : ⌊16 * (X:ℝ) / (k:ℝ)^2⌋₊ = 16 * X / k^2 := by
        rw [← Nat.cast_pow,← Nat.cast_ofNat (R:=ℝ) (n:=16),← Nat.cast_mul]
        exact Nat.floor_div_eq_div _ _
      unfold countPlus
      rw [floor]
      exact_mod_cast le_level ha s hk
    exact (mul_le_mul_of_nonneg_right le
      (log_nonneg (by exact_mod_cast hx : (1:ℝ) ≤ X))).trans (weight_estimate bound hk hx fit)
  · rw [level_vanish s (by omega : 16 * X < k^2),card_empty,Nat.cast_zero,zero_mul]
    unfold weight
    positivity

/-- A bound for an arbitrary finite collection of integers with thin supports. -/
theorem thin_bound :
    ∃ D : ℝ, 0 < D ∧ ∀ A : Finset ℕ, Thin A → ∀ X : ℕ, 0 < X →
      (∀ m ∈ A, 1 < m ∧ m ≤ X) → (A.card : ℝ) * log X ≤ D * X := by
  obtain ⟨C,cp,hc⟩ := uniform_prime_bound
  have pos (k : ℕ) : 0 ≤ weight C k := by unfold weight; positivity
  have nn : 0 ≤ ∑' k : ℕ, weight C k := tsum_nonneg pos
  refine ⟨16 * (∑' k : ℕ, weight C k) + 1,by positivity,?_⟩
  intro A ha X hx s
  have le : ∑ k ∈ Icc 1 A.card, weight C k ≤ ∑' k : ℕ, weight C k :=
    (weight_sum C).sum_le_tsum _ (fun k _ => pos k)
  calc
    _ = ∑ k ∈ Icc 1 A.card, ((level A k).card : ℝ) * log X := by
      rw [← sum_mul,← Nat.cast_sum,← layers]
    _ ≤ ∑ k ∈ Icc 1 A.card, 16 * (X:ℝ) * weight C k :=
      sum_le_sum fun k hk => levels_weighted ha s cp hc (mem_Icc.mp hk).1 hx
    _ = 16 * (X:ℝ) * ∑ k ∈ Icc 1 A.card, weight C k := (mul_sum _ _ _).symm
    _ ≤ 16 * (X:ℝ) * ∑' k : ℕ, weight C k := mul_le_mul_of_nonneg_left le (by positivity)
    _ ≤ _ := by nlinarith [Nat.cast_nonneg (α:=ℝ) X]

end
end ThinPrimeSets

theorem OMA.solution : OMA.R_oeis_a397128_R2_H2_R1.H2 := by
  exact ThinPrimeSets.thin_bound
