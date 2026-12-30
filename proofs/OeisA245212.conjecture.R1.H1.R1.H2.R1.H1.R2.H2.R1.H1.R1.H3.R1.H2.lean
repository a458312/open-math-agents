import OMAReductions.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1_H3_R1

-- Step OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1.H1.R1.H3.R1.H2: hypothesis H2 of reduction OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1.H1.R1.H3.R1
-- Credit: @a458312

/-
The final prime is forced by the first four powers and the last exponent.
For primes below 320 we can test the intervals directly. Above that
cutoff use a shared exponent test. If a threshold x must use the last
prime power q^f, evaluating the threshold inequality at q^f and at x
gives q^(f-2) <= k*(f+1) and x <= k*(f+1)*q^f.
The best lower and upper tests on f can come from different thresholds.
The interval certificates only use kernel computation.
-/

namespace SevenSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

def Abundant (r p q : ℕ) : Prop :=
  8*(r-1)*(p-1)*(q-1)<7*r*p*q

lemma abundance_lower {r p q a b c : ℕ} (h : Abundant r p q)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (ar : a ≤ r) (bp : b ≤ p) (cq : c ≤ q) :
    Abundant a b c :=
  OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1_H3_R1.abundance_lower h ha hb hc ar bp cq

def Pair (r p : ℕ) : Prop :=
  (r=11 ∧ p ∈ [13,17,19,23,29,31,37,41,43,47]) ∨
  (r=13 ∧ p ∈ [17,19,23,29,31]) ∨
  (r=17 ∧ p ∈ [19,23])

def Unlimited (r p : ℕ) : Prop := (r=11 ∧ p≤23) ∨ (r=13 ∧ p≤19)

/- Local prime powers and the condition at the first power of 3. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ed939af22be439c6938c9f09b60c04cd2819d8f1/proofs/OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1.H1.R1.H1.lean
-- Credit: @a458312
def moment (p h : ℕ) := ∑ i ∈ range h, p^i*(i+1)
def geom (p h : ℕ) := ∑ i ∈ range h, p^i

def scale (p e : ℕ) := (e+1)*p^e

def denom (p e t : ℕ) :=
  if t ≤ p then e+1
  else if t ≤ p^e then (e+1)*(p-1)^2
  else scale p e

-- The two telescoping identities also underlie LastDivisor.identities.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cbad75bd9108519e917624c8a24d87c542f54638/proofs/OeisA245212.conjecture.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.lean
lemma telescoping {p : ℕ} (hp : 3 ≤ p) (e : ℕ) :
    (p-1)*geom p (e+1) + 1 = p*p^e ∧
    (p-1)*moment p (e+1) + geom p (e+1) = p*scale p e := by
  obtain ⟨q,hq⟩ : ∃ q, p = q+1 := ⟨p-1,by omega⟩
  subst p
  simp only [Nat.add_sub_cancel,geom,moment,scale]
  induction e with
  | zero => simp
  | succ e ih =>
    rw [sum_range_succ,sum_range_succ (fun i => (q+1)^i*(i+1)),pow_succ]
    constructor
    · linarith only [ih.1]
    · linarith only [ih.2]

lemma scale_pos {p : ℕ} (hp : 3 ≤ p) (e : ℕ) : 0 < scale p e := by
  unfold scale
  positivity

lemma coarse {p e : ℕ} (hp : 3 ≤ p) (he : 0 < e) :
    scale p e < moment p (e+1) ∧ p^e < geom p (e+1) ∧ geom p (e+1) ≤ scale p e := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  have qa : 0 < moment p (j+1) := by
    unfold moment
    rw [sum_range_succ]
    positivity
  have qb : 0 < geom p (j+1) := by
    unfold geom
    rw [sum_range_succ]
    positivity
  have qb' : geom p (j+1+1) ≤ scale p (j+1) := by
    obtain ⟨b,_⟩ := telescoping hp (j+1)
    have h := Nat.mul_le_mul_right (p^(j+1)) (show p ≤ (p-1)*(j+1+1) by
      have := Nat.mul_le_mul_left (p-1) (show 2 ≤ j+1+1 by omega)
      omega)
    apply Nat.le_of_mul_le_mul_left _ (show 0 < p-1 by omega)
    unfold scale
    linarith only [h,b]
  refine ⟨?_,?_,qb'⟩
  · unfold moment at *
    rw [sum_range_succ,mul_comm _ (j+1+1)]
    exact Nat.lt_add_of_pos_left qa
  · unfold geom at *
    rw [sum_range_succ]
    exact Nat.lt_add_of_pos_left qb

lemma closed {p : ℕ} (hp : 3 ≤ p) (e : ℕ) :
    (p-1)^2*moment p (e+1) = p*((e+1)*(p-1)-1)*p^e + 1 ∧
    (p-1)^2*geom p (e+1) + (p-1) = p*(p-1)*p^e := by
  obtain ⟨b,a⟩ := telescoping hp e
  have h : 1 ≤ (e+1)*(p-1) := Nat.mul_pos (Nat.succ_pos _) (show 0 < p-1 by omega)
  have he := congrArg (fun z : ℕ => p*z*p^e) (Nat.sub_add_cancel h)
  change p*((e+1)*(p-1)-1+1)*p^e = p*((e+1)*(p-1))*p^e at he
  unfold scale at a
  constructor
  · linarith only [congrArg (fun z : ℕ => (p-1)*z) a,b,he]
  · linarith only [congrArg (fun z : ℕ => (p-1)*z) b]

lemma edge {r p e : ℕ} (hr : 3 ≤ r) (hp : r ≤ p) (he : 8 ≤ e) :
    (r-1)*moment p (e+1) ≤ r*scale p e ∧
    9*((r-1)*geom p (e+1)) ≤ r*scale p e := by
  obtain ⟨b,a⟩ := telescoping (hr.trans hp) e
  have cmp := OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1.ratio_step (by omega : 1 ≤ r) hp
  have pos : 0 < p-1 := by omega
  constructor
  · apply Nat.le_of_mul_le_mul_left _ pos
    linarith only [Nat.mul_le_mul_right (scale p e) cmp,
      Nat.mul_le_mul_left (r-1) (show (p-1)*moment p (e+1) ≤ p*scale p e by omega)]
  · have u : 9*((p-1)*geom p (e+1)) ≤ p*scale p e := by
      unfold scale
      linarith only [b,Nat.mul_le_mul_right (p*p^e) (show 9 ≤ e+1 by omega)]
    apply Nat.le_of_mul_le_mul_left _ pos
    linarith only [Nat.mul_le_mul_right (scale p e) cmp,Nat.mul_le_mul_left (r-1) u]

def Equation (r p q a b j i f : ℕ) : Prop :=
  moment 3 (a+1)*moment 7 (b+1)*moment r (j+1)*moment p (i+1)*moment q (f+1)+
  geom 3 (a+1)*geom 7 (b+1)*geom r (j+1)*geom p (i+1)*geom q (f+1) =
  2*(scale 3 a*scale 7 b*scale r j*scale p i*scale q f)

lemma no_four {r p q b j i f : ℕ} (hr : 11 ≤ r) (hp : 13 ≤ p) (hq : 17 ≤ q)
    (hb : 8 ≤ b) (hj : 8 ≤ j) (hi : 8 ≤ i) (hf : 8 ≤ f) :
    ¬ Equation r p q 4 b j i f := by
  intro eq
  unfold Equation at eq
  rw [show moment 3 (4+1)=547 by decide +kernel,
      show geom 3 (4+1)=121 by decide +kernel,
      show scale 3 4=405 by decide +kernel] at eq
  have x := edge (by decide : 3 ≤ 7) le_rfl hb
  have y := edge (by decide : 3 ≤ 11) hr hj
  have z := edge (by decide : 3 ≤ 13) hp hi
  have t := edge (by decide : 3 ≤ 17) hq hf
  have m := Nat.mul_le_mul (Nat.mul_le_mul x.1 y.1) (Nat.mul_le_mul z.1 t.1)
  have g := Nat.mul_le_mul (Nat.mul_le_mul x.2 y.2) (Nat.mul_le_mul z.2 t.2)
  norm_num only [Nat.reduceSub] at m g
  have pos := Nat.mul_pos
    (Nat.mul_pos (scale_pos (by decide : 3 ≤ 7) b) (scale_pos (by omega : 3 ≤ r) j))
    (Nat.mul_pos (scale_pos (by omega : 3 ≤ p) i) (scale_pos (by omega : 3 ≤ q) f))
  linarith only [m,g,pos,eq]

def Grid (x e : ℕ) : Prop :=
  8 ≤ e ∧ 4 ∣ e ∧ (x=3 ∨ e%12=0 ∨ e%12=8 ∧ x%9≠7)

lemma initial_bounds {r p q a b j i f : ℕ} (hr : 11 ≤ r) (rp : r < p) (pq : p < q)
    (p0 : p.Prime) (q0 : q.Prime)
    (eq : Equation r p q a b j i f) (a0 : 0 < a) (a4 : 4 ∣ a)
    (gb : Grid 7 b) (gj : Grid r j) (gi : Grid p i) (gf : Grid q f) :
    Grid 3 a ∧ 12 ≤ b ∧ 12 ∣ b ∧ 13 ≤ p ∧ 17 ≤ q := by
  have n12 : p ≠ 12 := fun h => (by decide : ¬Nat.Prime 12) (h ▸ p0)
  have hp : 13 ≤ p := by omega
  have hq : 17 ≤ q := by
    by_contra! h
    have low : 14 ≤ q := by omega
    interval_cases q <;> norm_num at q0
  have n4 : a≠4 := by
    rintro rfl
    exact no_four hr hp hq gb.1 gj.1 gi.1 gf.1 eq
  have b12 : b%12=0 := by
    rcases gb.2.2 with z|z|z
    · contradiction
    · exact z
    exact (z.2 (by decide)).elim
  have bl := gb.1
  exact ⟨⟨by omega,a4,Or.inl rfl⟩,by omega,by omega,hp,hq⟩

/- Apply the threshold and divisor estimates proved in the parent reduction. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ed939af22be439c6938c9f09b60c04cd2819d8f1/proofs/OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1.H1.R1.H1.lean
-- Credit: @a458312
lemma upper_denom {p : ℕ} (hp : 3 ≤ p) (e t : ℕ) :
    denom p e t ≤ (e+1)*((if p < t then p^2 else 1)*(if p^e < t then p^e else 1)) :=
  OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1_H3_R1.upper_denom hp e t

lemma smaller {p t e : ℕ} (h : 3 ≤ p) :
    denom p e t ≤ ((e+1)*(p-1)^2)*(if p^e < t then p^e else 1) :=
  OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1_H3_R1.smaller h

def argument (r p q a b j i f : ℕ) := 3^a*7^b*r^j*p^i*q^f

def fiveTau (a b j i f : ℕ) := (a+1)*(b+1)*(j+1)*(i+1)*(f+1)

def price (r p a b j i f : ℕ) := 15*fiveTau a b j i f*(12*(r-1)*(p-1))^2

def Threshold (r p q a b j i f : ℕ) : Prop :=
  ∀ t : ℕ, (t ≤ 3^a ∨ t ≤ 7^b ∨ t ≤ r^j ∨ t ≤ p^i ∨ t ≤ q^f) →
    t ≤ 15*(denom 3 a t*(denom 7 b t*(denom r j t*(denom p i t*denom q f t))))

lemma tau_by_size {r p q a b j i f L : ℕ} (hr : 11 ≤ r) (hp : 13 ≤ p) (hq : 17 ≤ q)
    (h : argument r p q a b j i f < 2^L) :
    fiveTau a b j i f ≤ ((2*L+32)/5)^5/5040 :=
  OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1_H3_R1.tau_by_size hr hp hq h

/- Work directly with the bound in H1. -/
lemma pair_bounds {r p : ℕ} (h : Pair r p) :
    (r=11 ∧ p ≤ 47 ∧ p≠30) ∨ (r=13 ∧ p ≤ 31) ∨ (r=17 ∧ p ≤ 23) := by
  unfold Pair at h
  simp at h
  rcases h with ⟨rfl,v⟩|⟨rfl,v⟩|⟨rfl,v⟩
  · left
    refine ⟨rfl,?_⟩
    omega
  · right; left
    exact ⟨rfl,by omega⟩
  · right; right
    exact ⟨rfl,by omega⟩

lemma limited_price {r p q : ℕ} (h : Pair r p) (e : Abundant r p q)
    (_pq : p < q) (hb : q < 320) :
    (r-1)*(p-1)*(q-1) ≤ 89040 := by
  rcases pair_bounds h with ⟨rfl,t,n⟩|⟨rfl,t⟩|⟨rfl,t⟩
  · by_cases s : p ≤ 29
    · exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ (show p-1 ≤ 28 by omega))
        (show q-1 ≤ 318 by omega)).trans (by decide)
    have z : q<185 := by
      by_contra! a
      have c := abundance_lower e (by decide) (by decide) (by decide)
        le_rfl (show 31≤p by omega) a
      exact (by unfold Abundant;decide : ¬Abundant 11 31 185) c
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ (show p-1 ≤ 46 by omega))
      (show q-1 ≤ 183 by omega)).trans (by decide)
  · by_cases s : p ≤ 23
    · exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ (show p-1 ≤ 22 by omega))
        (show q-1 ≤ 318 by omega)).trans (by decide)
    have z : q<112 := by
      by_contra! a
      have c := abundance_lower e (by decide) (by decide) (by decide)
        le_rfl (show 23≤p by omega) a
      exact (by unfold Abundant;decide : ¬Abundant 13 23 112) c
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ (show p-1 ≤ 30 by omega))
      (show q-1 ≤ 110 by omega)).trans (by decide)
  by_cases s : p ≤ 18
  · exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ (show p-1 ≤ 17 by omega))
      (show q-1 ≤ 318 by omega)).trans (by decide)
  have z : q<54 := by
    by_contra! a
    have c := abundance_lower e (by decide) (by decide) (by decide)
      le_rfl (show 19≤p by omega) a
    exact (by unfold Abundant;decide : ¬Abundant 17 19 54) c
  exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ (show p-1 ≤ 22 by omega))
    (show q-1 ≤ 52 by omega)).trans (by decide)

structure Situation (r p q a b j i f : ℕ) : Prop where
  hr : 11 ≤ r
  hp : 13 ≤ p
  hq : 17 ≤ q
  rp : r < p
  pq : p < q
  r0 : r.Prime
  p0 : p.Prime
  q0 : q.Prime
  pairs : Pair r p
  alt : Unlimited r p ∨ q < 320
  exc : ¬ (r=17 ∧ p=19 ∧ q=53)
  ab : Abundant r p q
  ga : Grid 3 a
  gb : Grid 7 b
  gj : Grid r j
  gi : Grid p i
  gf : Grid q f
  b0 : 12 ≤ b
  b1 : 12 ∣ b
  parity : ((a/2+1)*(b/2+1)*(j/2+1)*(i/2+1)*(f/2+1))%8 = 1
  bound : argument r p q a b j i f < 2^6656
  size : argument r p q a b j i f ≤ (price r p a b j i f*(q-1)^2)^31
  thresh : Threshold r p q a b j i f
  eq : Equation r p q a b j i f

def tauCost (L : ℕ) := ((2*L+32)/5)^5/5040

lemma small_step {r p q a b j i f L H : ℕ} (h : Situation r p q a b j i f)
    (lt : q < 320) (s : argument r p q a b j i f < 2^L)
    (c : (15*tauCost L*(12*89040)^2)^31 < 2^H) :
    argument r p q a b j i f < 2^H := by
  apply lt_of_le_of_lt h.size
  apply lt_of_le_of_lt _ c
  apply Nat.pow_le_pow_left
  unfold price
  rw [mul_assoc, ← mul_pow, mul_assoc 12, mul_assoc 12]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 15 (tau_by_size h.hr h.hp h.hq s))
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left 12 (limited_price h.pairs h.ab h.pq lt)) 2)

lemma boxed {r p q a b j i f : ℕ} (h : Situation r p q a b j i f) (lt : q < 320) :
    argument r p q a b j i f < 2^2560 := by
  have s := small_step (H:=4096) h lt h.bound (by decide +kernel)
  have t := small_step (H:=2816) h lt s (by decide +kernel)
  exact small_step h lt t (by decide +kernel)

lemma full_size {r p q a b j i f : ℕ} (h : Situation r p q a b j i f) :
    argument r p q a b j i f < 2^6656 := h.bound

end SevenSupport

/- At each of the four prefix powers use only the prices at strictly smaller thresholds. -/

namespace SevenSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

lemma price_before {s : Finset ℕ} {v w : ℕ → ℕ} {k : ℕ}
    (hp : ∀ i ∈ s, 0 < v i)
    (h : ∀ i ∈ s, v i ≤ k * ∏ j ∈ s.filter (fun j => v j < v i), v j ^ w j)
    (i : ℕ) (hi : i ∈ s) :
    v i ≤ k^(∏ j ∈ s.filter (fun j => v j < v i), (w j+1)) := by
  let a := s.filter (fun j => v j < v i)
  apply (h i hi).trans
  refine sorted_bound a v w k (fun j hj => hp j (mem_filter.mp hj).1) ?_
  intro j hj
  obtain ⟨sj,b⟩ := mem_filter.mp hj
  have cmp : a.filter (fun l => v l < v j) = s.filter (fun l => v l < v j) := by
    ext x
    simp only [mem_filter,a]
    exact ⟨fun z => ⟨z.1.1,z.2⟩,fun z => ⟨⟨z.1,z.2.trans b⟩,z.2⟩⟩
  rw [cmp]
  exact h j sj

def precedes (x t : ℕ) := if x<t then 1 else 0
def prior (x y z u t : ℕ) := precedes x t + precedes y t + precedes z t + precedes u t

lemma one_event (x t : ℕ) : (if x<t then 1+1 else 1) = 2^(precedes x t) := by
  unfold precedes
  split <;> rfl

lemma rank_by_events {x y z u p g k d : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hu : 0 < u)
    (hp : 3 ≤ p) (hg : 8 ≤ g) (hk : 0 < k)
    (bound : ∀ t : ℕ, (t ≤ x ∨ t ≤ y ∨ t ≤ z ∨ t ≤ u ∨ t ≤ p^g) →
      t ≤ k * ((if x < t then x else 1)*(if y < t then y else 1)*
        (if z < t then z else 1)*(if u < t then u else 1)*
        (if p^g < t then p^g else 1)*(if p < t then p^d else 1))) :
    ∀ t : ℕ, (t=x ∨ t=y ∨ t=z ∨ t=u) → t ≤ k^(2^(prior x y z u t)*(2*(d+1))) := by
  let v : ℕ → ℕ
    | 0 => x
    | 1 => y
    | 2 => z
    | 3 => u
    | 4 => p^g
    | _ => p
  let w : ℕ → ℕ := fun i => if i=5 then d else 1
  have hh (i : ℕ) (hi : i ∈ range 6) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by
    rw [mem_range] at hi
    omega
  have pos (i : ℕ) (hi : i ∈ range 6) : 0 < v i := by
    rcases hh i hi with rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [v] <;> positivity
  have cut (i : ℕ) (hi : i ∈ range 6) :
      v i ≤ k * ∏ j ∈ (range 6).filter (fun j => v j < v i), v j ^ w j := by
    have le : p ≤ p^g := by
      simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < p by omega)
        (show 1 ≤ g by omega)
    have h : v i ≤ x ∨ v i ≤ y ∨ v i ≤ z ∨ v i ≤ u ∨ v i ≤ p^g := by
      rcases hh i hi with rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [v] <;> omega
    rw [prod_filter]
    simpa [prod_range_succ,v,w] using bound (v i) h
  intro t ht
  obtain ⟨i,hi,eq⟩ : ∃ i ∈ range 6, v i=t := by
    rcases ht with rfl|rfl|rfl|rfl
    · exact ⟨0,by decide,rfl⟩
    · exact ⟨1,by decide,rfl⟩
    · exact ⟨2,by decide,rfl⟩
    exact ⟨3,by decide,rfl⟩
  have h := price_before (v:=v) (w:=w) pos cut i hi
  rw [eq,prod_filter] at h
  apply h.trans
  apply Nat.pow_le_pow_right hk
  have l : (if p^g < t then 1+1 else 1) ≤ 2 := by split <;> decide
  have r : (if p < t then d+1 else 1) ≤ d+1 := by split <;> omega
  have fst : (∏ i ∈ range 4, if v i<t then w i+1 else 1) = 2^(prior x y z u t) := by
    unfold prior
    simp only [prod_range_succ,range_zero,prod_empty,one_mul,pow_add]
    change (if x<t then 1+1 else 1)*(if y<t then 1+1 else 1)*
      (if z<t then 1+1 else 1)*(if u<t then 1+1 else 1)=_
    rw [one_event,one_event,one_event,one_event]
  rw [prod_range_succ,prod_range_succ,fst,mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul l r)

end SevenSupport

/- Two versions of the rank bound and the constraints on the four ranks. -/

namespace SevenSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

def Ranked (L x y z u : ℕ) : Prop :=
  ∀ t : ℕ, (t=x ∨ t=y ∨ t=z ∨ t=u) → t ≤ 2^(L*2^prior x y z u t)

lemma rank_full {r p q a b j i f L : ℕ} (h : Situation r p q a b j i f)
    (bound : price r p a b j i f*(q-1)^2 ≤ 2^L) :
    Ranked (L*2) (3^a) (7^b) (r^j) (p^i) := by
  have hr := h.hr
  have hp := h.hp
  have hq := h.hq
  have r1 : 0 < r-1 := by omega
  have p1 : 0 < p-1 := by omega
  have q1 : 0 < q-1 := by omega
  have k0 : 0 < price r p a b j i f*(q-1)^2 := by unfold price fiveTau; positivity
  let k := price r p a b j i f*(q-1)^2
  intro t ht
  have c := rank_by_events (d:=0) (x:=3^a) (y:=7^b) (z:=r^j) (u:=p^i)
    (by positivity) (by positivity) (by positivity) (by positivity)
    (by omega : 3 ≤ q) h.gf.1 k0
  have ok : ∀ t : ℕ, (t ≤ 3^a ∨ t ≤ 7^b ∨ t ≤ r^j ∨ t ≤ p^i ∨ t ≤ q^f) →
      t ≤ k * ((if 3^a < t then 3^a else 1)*(if 7^b < t then 7^b else 1)*
        (if r^j < t then r^j else 1)*(if p^i < t then p^i else 1)*
        (if q^f < t then q^f else 1)*(if q < t then q^0 else 1)) := by
    intro t le
    have lim := Nat.mul_le_mul_left 15
      (Nat.mul_le_mul (smaller (e:=a) (t:=t) (by decide : 3 ≤ 3))
        (Nat.mul_le_mul (smaller (e:=b) (t:=t) (by decide : 3 ≤ 7))
          (Nat.mul_le_mul (smaller (e:=j) (t:=t) (show 3 ≤ r by omega))
            (Nat.mul_le_mul (smaller (e:=i) (t:=t) (show 3 ≤ p by omega))
              (smaller (e:=f) (t:=t) (show 3 ≤ q by omega))))))
    norm_num only [Nat.reduceSub] at lim
    simp only [pow_zero,ite_self,mul_one]
    exact (h.thresh t le).trans (lim.trans_eq (by unfold k price fiveTau;ring))
  apply (c ok t ht).trans
  apply (Nat.pow_le_pow_left bound _).trans
  rw [←pow_mul]
  apply le_of_eq
  congr 1
  ring

lemma early_pair (x y : ℕ) : precedes x y + precedes y x ≤ 1 := by
  unfold precedes
  split_ifs <;> omega

lemma early_zero {x y z u : ℕ} (a : x ≤ y) (b : x ≤ z) (c : x ≤ u) :
    prior x y z u x = 0 := by
  simp [prior,precedes,a.not_gt,b.not_gt,c.not_gt]

lemma earlier (x y z u : ℕ) :
    let a := prior x y z u x
    let b := prior x y z u y
    let c := prior x y z u z
    let d := prior x y z u u
    a < 4 ∧ b < 4 ∧ c < 4 ∧ d < 4 ∧ a+b+c+d ≤ 6 ∧ (a=0 ∨ b=0 ∨ c=0 ∨ d=0) := by
  have zero : ∃ t, (t=x ∨ t=y ∨ t=z ∨ t=u) ∧ prior x y z u t = 0 := by
    let t := min x (min y (min z u))
    have h₁ : t ≤ x := by unfold t;omega
    have h₂ : t ≤ y := by unfold t;omega
    have h₃ : t ≤ z := by unfold t;omega
    have h₄ : t ≤ u := by unfold t;omega
    exact ⟨t,by unfold t;omega,by simp [prior,precedes,h₁.not_gt,h₂.not_gt,h₃.not_gt,h₄.not_gt]⟩
  have h1 := early_pair x y
  have h2 := early_pair x z
  have h3 := early_pair x u
  have h4 := early_pair y z
  have h5 := early_pair y u
  have h6 := early_pair z u
  have diag (v : ℕ) : precedes v v = 0 := by simp [precedes]
  intro a b c d
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals try (simp only [a,b,c,d,prior,diag]; omega)
  obtain ⟨t,eq,hi⟩ := zero
  rcases eq with rfl|rfl|rfl|rfl <;> simp only [a,b,c,d] <;> omega

end SevenSupport

namespace SevenSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

lemma stack {d n d' n' x y z w : ℕ} (a : d*x ≤ n*y) (b : d'*z ≤ n'*w) :
    d*d'*(x*z) ≤ n*n'*(y*w) := by
  simpa only [mul_mul_mul_comm d x d' z,mul_mul_mul_comm n y n' w] using Nat.mul_le_mul a b

lemma compact_rank {r p q a b j i f : ℕ} (h : Situation r p q a b j i f) (qt : q<320) :
    Ranked 164 (3^a) (7^b) (r^j) (p^i) := by
  have t := tau_by_size h.hr h.hp h.hq (boxed h qt)
  have z := limited_price h.pairs h.ab h.pq qt
  have v : price r p a b j i f*(q-1)^2 ≤ 2^82 := by
    unfold price
    rw [mul_assoc, ← mul_pow, mul_assoc 12, mul_assoc 12]
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left 15 t)
      (Nat.pow_le_pow_left (Nat.mul_le_mul_left 12 z) 2)).trans (by decide +kernel)
  exact rank_full h v

end SevenSupport

/- Kernel evaluation of interval certificates for fixed support. -/

namespace SevenSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

structure Axis where
  x : ℕ
  l : ℕ
  u : ℕ
  deriving Inhabited

def degree (x t : ℕ) : ℕ :=
  if x=3 then 4*(t+2) else if x%9=7 then 12*(t+1) else 12*(t/2)+8+4*(t%2)

def Axis.low (s : Axis) := degree s.x s.l
def Axis.high (s : Axis) := degree s.x s.u
def Axis.bottom (s : Axis) := s.x^s.low
def Axis.top (s : Axis) := s.x^s.high
def Axis.small (s : Axis) := s.bottom*(s.low+1)
def Axis.large (s : Axis) := s.top*(s.high+1)
def Axis.g0 (s : Axis) := (s.x*s.bottom-1)/(s.x-1)
def Axis.g1 (s : Axis) := (s.x*s.top-1)/(s.x-1)
def Axis.m0 (s : Axis) := (s.x*s.small-s.g0)/(s.x-1)
def Axis.m1 (s : Axis) := (s.x*s.large-s.g1)/(s.x-1)

def Axis.fee (s : Axis) (t : ℕ) := if s.bottom<t then s.top else (s.x-1)^2
def checkFee (a b j i f : Axis) (t : ℕ) :=
  decide (t ≤ 15*(a.high+1)*(b.high+1)*(j.high+1)*(i.high+1)*(f.high+1)*
    (a.fee t*b.fee t*j.fee t*i.fee t*f.fee t))

def feasible (a b j i f : Axis) : Bool :=
  let u := a.small*b.small*j.small*i.small*f.small
  let v := a.large*b.large*j.large*i.large*f.large
  let x := a.m0*b.m0*j.m0*i.m0*f.m0
  let y := a.m1*b.m1*j.m1*i.m1*f.m1
  let w := a.g0*b.g0*j.g0*i.g0*f.g0
  let z := a.g1*b.g1*j.g1*i.g1*f.g1
  decide (x*v+z*u ≤ 2*u*v) &&
  decide (2*u*v ≤ y*u+w*v) &&
  decide (a.bottom*b.bottom*j.bottom*i.bottom*f.bottom < 2^2560) &&
  checkFee a b j i f a.bottom &&
  checkFee a b j i f b.bottom &&
  checkFee a b j i f j.bottom &&
  checkFee a b j i f i.bottom &&
  checkFee a b j i f f.bottom

def Axis.score (s : Axis) : ℕ :=
  ((s.high - s.low)*1000000000) / ((s.x-1)*(s.high+1)*(s.low+1))

def choice (a b j i f : Axis) : ℕ :=
  let v := max (max (max (max a.score b.score) j.score) i.score) f.score
  if a.score=v then 0 else if b.score=v then 1 else if j.score=v then 2 else if i.score=v then 3 else 4

def Axis.middle (s : Axis) := (2*(s.l+1)*(s.u+1))/(s.l+s.u+2)-1
def Axis.left (s : Axis) : Axis := ⟨s.x,s.l,s.middle⟩
def Axis.right (s : Axis) : Axis := ⟨s.x,s.middle+1,s.u⟩

def sweep5 : ℕ → Axis → Axis → Axis → Axis → Axis → Bool :=
  Nat.rec (motive:= fun _ => Axis → Axis → Axis → Axis → Axis → Bool)
  (fun _ _ _ _ _ => false)
  (fun _ run a b j i f =>
   if feasible a b j i f then
     match choice a b j i f with
     | 0 => run a.left b j i f && run a.right b j i f
     | 1 => run a b.left j i f && run a b.right j i f
     | 2 => run a b j.left i f && run a b j.right i f
     | 3 => run a b j i.left f && run a b j i.right f
     | _ => run a b j i f.left && run a b j i f.right
   else true)

def clear5 (r p q : ℕ) : Bool :=
  sweep5 90 ⟨3,0,208⟩ ⟨7,0,39⟩ ⟨r,0,63⟩ ⟨p,0,63⟩ ⟨q,0,108⟩

end SevenSupport
/- Interpolation of the two product terms and the threshold costs inside each box. -/

namespace SevenSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ed939af22be439c6938c9f09b60c04cd2819d8f1/proofs/OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1.H1.R1.H1.lean
-- Credit: @a458312
-- Adapted from the exponent monotonicity lemmas in our four-prime case.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1cf2d8b12854c94ed6b5db97bb3a2bba89a6f38b/proofs/OeisA245212.conjecture.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.lean#L68-L101
lemma decrease {p : ℕ} (hp : 3 ≤ p) (e : ℕ) :
    geom p (e+1+1)*scale p e ≤ geom p (e+1)*scale p (e+1) := by
  have b : geom p (e+1+1) = p*geom p (e+1) + 1 := by
    unfold geom
    rw [sum_range_succ',mul_sum]
    simp only [pow_zero,pow_succ',add_comm]
  have low : e+1 ≤ geom p (e+1) := by
    calc
      _ = ∑ _j ∈ range (e+1), 1 := by simp
      _ ≤ _ := sum_le_sum fun i _ => Nat.one_le_pow i p (by omega)
  have w := low.trans (Nat.le_mul_of_pos_left _ (show 0 < p by omega))
  unfold scale
  rw [b,pow_succ p e]
  linarith only [Nat.mul_le_mul_right (p^e) w]

lemma monoG {p i a : ℕ} (hp : 3 ≤ p) (h : i ≤ a) :
    geom p (a+1)*scale p i ≤ geom p (i+1)*scale p a := by
  induction a, h using Nat.le_induction with
  | base => exact le_rfl
  | succ a h ih =>
    apply Nat.le_of_mul_le_mul_right _ (scale_pos hp a)
    linarith only [Nat.mul_le_mul_right (scale p i) (decrease hp a),
      Nat.mul_le_mul_right (scale p (a+1)) ih]

lemma monoM {p i a : ℕ} (hp : 3 ≤ p) (h : i ≤ a) :
    moment p (i+1)*scale p a ≤ moment p (a+1)*scale p i := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < p-1 by omega)
  linarith only [monoG hp h,congrArg (fun y => y*scale p a) (telescoping hp i).2,
    congrArg (fun y => y*scale p i) (telescoping hp a).2]

lemma on_grid {x e : ℕ} (g : Grid x e) : ∃ t, degree x t = e := by
  obtain ⟨hl,hd,h⟩ := g
  by_cases v : x=3
  · exact ⟨e/4-2,by unfold degree;rw [if_pos v];omega⟩
  by_cases w : x%9=7
  · exact ⟨e/12-1,by unfold degree;rw [if_neg v,if_pos w];omega⟩
  by_cases z : e%12=0
  · exact ⟨2*(e/12)-1,by unfold degree;rw [if_neg v,if_neg w];omega⟩
  exact ⟨2*(e/12),by unfold degree;rw [if_neg v,if_neg w];omega⟩

lemma grid_rise {x a b : ℕ} (h : a ≤ b) : degree x a ≤ degree x b := by
  unfold degree
  split_ifs <;> omega

lemma grid_step {x a b : ℕ} (h : a < b) : degree x a < degree x b := by
  unfold degree
  split_ifs <;> omega

def Axis.has (s : Axis) (e : ℕ) := ∃ k, s.l ≤ k ∧ k ≤ s.u ∧ degree s.x k=e

lemma Axis.bounds {s : Axis} {e : ℕ} (m : s.has e) : s.low ≤ e ∧ e ≤ s.high := by
  obtain ⟨k,a,b,rfl⟩ := m
  exact ⟨grid_rise a,grid_rise b⟩

lemma Axis.divide {s : Axis} {e : ℕ} (m : s.has e) : s.left.has e ∨ s.right.has e := by
  obtain ⟨k,a,b,rfl⟩ := m
  rcases le_or_gt k s.middle with h|h
  · exact Or.inl ⟨k,a,h,rfl⟩
  exact Or.inr ⟨k,h,b,rfl⟩

lemma Axis.low_eq {s : Axis} (hp : 3 ≤ s.x) :
    s.g0 = geom s.x (s.low+1) ∧ s.m0 = moment s.x (s.low+1) := by
  have pos : 0 < s.x-1 := by omega
  have g : s.g0 = geom s.x (s.low+1) := by
    unfold g0 bottom
    rw [← (telescoping hp s.low).1,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ pos]
  have z : s.small = scale s.x s.low := by unfold small bottom scale;ring
  refine ⟨g,?_⟩
  unfold m0
  rw [z,g,← (telescoping hp s.low).2,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ pos]

lemma Axis.high_eq {s : Axis} (hp : 3 ≤ s.x) :
    s.g1 = geom s.x (s.high+1) ∧ s.m1 = moment s.x (s.high+1) := by
  have pos : 0 < s.x-1 := by omega
  have g : s.g1 = geom s.x (s.high+1) := by
    unfold g1 top
    rw [← (telescoping hp s.high).1,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ pos]
  have z : s.large = scale s.x s.high := by unfold large top scale;ring
  refine ⟨g,?_⟩
  unfold m1
  rw [z,g,← (telescoping hp s.high).2,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ pos]

lemma Axis.estimates {s : Axis} {e : ℕ} (hp : 3 ≤ s.x) (m : s.has e) :
    scale s.x e*s.m0 ≤ s.small*moment s.x (e+1) ∧
    scale s.x e*s.g1 ≤ s.large*geom s.x (e+1) ∧
    s.large*moment s.x (e+1) ≤ scale s.x e*s.m1 ∧
    s.small*geom s.x (e+1) ≤ scale s.x e*s.g0 := by
  have u : s.small = scale s.x s.low := by unfold small bottom scale;ring
  have v : s.large = scale s.x s.high := by unfold large top scale;ring
  obtain ⟨g₀,m₀⟩ := low_eq hp
  obtain ⟨g₁,m₁⟩ := high_eq hp
  rw [u,v,g₀,g₁,m₀,m₁]
  obtain ⟨a,b⟩ := bounds m
  exact ⟨by simpa only [mul_comm] using monoM hp a,
    by simpa only [mul_comm] using monoG hp b,by simpa only [mul_comm] using monoM hp b,
    by simpa only [mul_comm] using monoG hp a⟩

lemma Axis.price {s : Axis} {e : ℕ} (hp : 3 ≤ s.x) (m : s.has e)
    (ep : 8 ≤ e) (t : ℕ) : denom s.x e t ≤ (s.high+1)*s.fee t := by
  obtain ⟨a,b⟩ := bounds m
  have pos : 0 < s.x := by omega
  have cheap : 1 ≤ (s.x-1)^2 := Nat.one_le_pow _ _ (by omega)
  unfold fee bottom top
  split
  · have am : (s.x-1)^2 ≤ s.x^s.high := (Nat.pow_le_pow_left (Nat.sub_le _ _) 2).trans
      (Nat.pow_le_pow_right pos (by omega))
    unfold denom
    split
    · exact (show e+1 ≤ s.high+1 by omega).trans
        (Nat.le_mul_of_pos_right _ (pow_pos pos _))
    split
    · exact Nat.mul_le_mul (by omega) am
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right pos b)
  rename_i h
  have up : t ≤ s.x^e := (le_of_not_gt h).trans (Nat.pow_le_pow_right pos a)
  unfold denom
  split
  · exact (show e+1 ≤ s.high+1 by omega).trans (Nat.le_mul_of_pos_right _ cheap)
  exact Nat.mul_le_mul_right _ (by omega)

end SevenSupport

/- Every putative solution passes all tests on each containing box. -/

namespace SevenSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

structure Placed (s : Axis) (x e : ℕ) : Prop where
  atBase : s.x=x
  atIndex : s.has e

lemma Placed.part {s : Axis} {x e : ℕ} (h : Placed s x e) :
    Placed s.left x e ∨ Placed s.right x e := by
  rcases Axis.divide h.atIndex with l|r
  · exact Or.inl ⟨h.atBase,l⟩
  exact Or.inr ⟨h.atBase,r⟩

lemma Placed.data {s : Axis} {x e : ℕ} (h : Placed s x e) (hp : 3 ≤ x) (ep : 8 ≤ e) :
    scale x e*s.m0 ≤ s.small*moment x (e+1) ∧
    scale x e*s.g1 ≤ s.large*geom x (e+1) ∧
    s.large*moment x (e+1) ≤ scale x e*s.m1 ∧
    s.small*geom x (e+1) ≤ scale x e*s.g0 ∧
    s.bottom ≤ x^e ∧ ∀ t : ℕ, denom x e t ≤ (s.high+1)*s.fee t := by
  obtain ⟨rfl,z⟩ := h
  obtain ⟨a,b,c,d⟩ := Axis.estimates hp z
  exact ⟨a,b,c,d,Nat.pow_le_pow_right (by omega) (Axis.bounds z).1,Axis.price hp z ep⟩

lemma add_ranges {P U V M G x y w z : ℕ} (pp : 0 < P) (eq : M+G=2*P)
    (a : P*x ≤ U*M) (b : P*z ≤ V*G) (c : V*M ≤ P*y) (d : U*G ≤ P*w) :
    x*V+z*U ≤ 2*U*V ∧ 2*U*V ≤ y*U+w*V := by
  have t := congrArg (fun m : ℕ => U*V*m) eq
  constructor
  · apply Nat.le_of_mul_le_mul_left _ pp
    linarith only [t,Nat.mul_le_mul_right V a,Nat.mul_le_mul_right U b]
  apply Nat.le_of_mul_le_mul_left _ pp
  linarith only [t,Nat.mul_le_mul_right U c,Nat.mul_le_mul_right V d]

set_option maxHeartbeats 1300000 in
lemma alive {r p q a b j i f : ℕ} {A B J I F : Axis}
    (h : Situation r p q a b j i f) (qt : q<320)
    (va : Placed A 3 a) (vb : Placed B 7 b) (vj : Placed J r j)
    (vi : Placed I p i) (vf : Placed F q f) :
    feasible A B J I F = true := by
  have hr : 3 ≤ r := (by decide : 3≤11).trans h.hr
  have hp : 3 ≤ p := (by decide : 3≤13).trans h.hp
  have hq : 3 ≤ q := (by decide : 3≤17).trans h.hq
  obtain ⟨a1,a2,a3,a4,a5,a6⟩ := va.data (by decide) h.ga.1
  obtain ⟨b1,b2,b3,b4,b5,b6⟩ := vb.data (by decide) h.gb.1
  obtain ⟨j1,j2,j3,j4,j5,j6⟩ := vj.data hr h.gj.1
  obtain ⟨i1,i2,i3,i4,i5,i6⟩ := vi.data hp h.gi.1
  obtain ⟨f1,f2,f3,f4,f5,f6⟩ := vf.data hq h.gf.1
  have pp := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
    (Nat.mul_pos (scale_pos (by decide : 3 ≤ 3) a) (scale_pos (by decide : 3 ≤ 7) b))
      (scale_pos hr j)) (scale_pos hp i)) (scale_pos hq f)
  have cut := add_ranges pp h.eq
    (stack (stack (stack (stack a1 b1) j1) i1) f1)
    (stack (stack (stack (stack a2 b2) j2) i2) f2)
    (stack (stack (stack (stack a3 b3) j3) i3) f3)
    (stack (stack (stack (stack a4 b4) j4) i4) f4)
  have ht := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul a5 b5) j5) i5) f5
  have z := ht.trans_lt (boxed h qt)
  have fee (t : ℕ) (le : t ≤ 3^a ∨ t ≤ 7^b ∨ t ≤ r^j ∨ t ≤ p^i ∨ t ≤ q^f) :
      checkFee A B J I F t=true := by
    have d := Nat.mul_le_mul_left 15 (Nat.mul_le_mul (a6 t)
      (Nat.mul_le_mul (b6 t) (Nat.mul_le_mul (j6 t) (Nat.mul_le_mul (i6 t) (f6 t)))))
    apply decide_eq_true
    exact (h.thresh t le).trans (d.trans_eq (by ring))
  unfold feasible
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨⟨cut,z⟩,fee _ (Or.inl a5)⟩,fee _ (Or.inr (Or.inl b5))⟩,
    fee _ (Or.inr (Or.inr (Or.inl j5)))⟩,fee _ (Or.inr (Or.inr (Or.inr (Or.inl i5))))⟩,
    fee _ (Or.inr (Or.inr (Or.inr (Or.inr f5))))⟩

end SevenSupport

/- Soundness of recursive splitting and coverage of the initial box. -/

namespace SevenSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

def scan (gate : Axis → Axis → Axis → Axis → Axis → Bool)
    (pick : Axis → Axis → Axis → Axis → Axis → ℕ) : ℕ → Axis → Axis → Axis → Axis → Axis → Bool :=
  Nat.rec (motive:= fun _ => Axis → Axis → Axis → Axis → Axis → Bool)
  (fun _ _ _ _ _ => false)
  (fun _ run a b j i f =>
   if gate a b j i f then
     match pick a b j i f with
     | 0 => run a.left b j i f && run a.right b j i f
     | 1 => run a b.left j i f && run a b.right j i f
     | 2 => run a b j.left i f && run a b j.right i f
     | 3 => run a b j i.left f && run a b j i.right f
     | _ => run a b j i f.left && run a b j i f.right
   else true)

set_option maxHeartbeats 65000 in
lemma descendScan {r p q a b j i f : ℕ} {A B J I F : Axis}
    (gate : Axis → Axis → Axis → Axis → Axis → Bool)
    (pick : Axis → Axis → Axis → Axis → Axis → ℕ)
    (valid : ∀ {A B J I F}, Placed A 3 a → Placed B 7 b → Placed J r j →
      Placed I p i → Placed F q f → gate A B J I F = true)
    (va : Placed A 3 a) (vb : Placed B 7 b) (vj : Placed J r j)
    (vi : Placed I p i) (vf : Placed F q f) (depth : ℕ)
    (ok : scan gate pick depth A B J I F=true) : False := by
  induction depth generalizing A B J I F with
  | zero => exact Bool.false_ne_true ok
  | succ depth ih =>
    have pass := valid va vb vj vi vf
    change (if gate A B J I F then
       match pick A B J I F with
       | 0 => scan gate pick depth A.left B J I F && scan gate pick depth A.right B J I F
       | 1 => scan gate pick depth A B.left J I F && scan gate pick depth A B.right J I F
       | 2 => scan gate pick depth A B J.left I F && scan gate pick depth A B J.right I F
       | 3 => scan gate pick depth A B J I.left F && scan gate pick depth A B J I.right F
       | _ => scan gate pick depth A B J I F.left && scan gate pick depth A B J I F.right
      else true)=true at ok
    rw [if_pos pass] at ok
    split at ok
    · obtain ⟨le,ri⟩ := Bool.and_eq_true_iff.mp ok
      rcases va.part with z|z
      · exact ih z vb vj vi vf le
      exact ih z vb vj vi vf ri
    · obtain ⟨le,ri⟩ := Bool.and_eq_true_iff.mp ok
      rcases vb.part with z|z
      · exact ih va z vj vi vf le
      exact ih va z vj vi vf ri
    · obtain ⟨le,ri⟩ := Bool.and_eq_true_iff.mp ok
      rcases vj.part with z|z
      · exact ih va vb z vi vf le
      exact ih va vb z vi vf ri
    · obtain ⟨le,ri⟩ := Bool.and_eq_true_iff.mp ok
      rcases vi.part with z|z
      · exact ih va vb vj z vf le
      exact ih va vb vj z vf ri
    · obtain ⟨le,ri⟩ := Bool.and_eq_true_iff.mp ok
      rcases vf.part with z|z
      · exact ih va vb vj vi z le
      exact ih va vb vj vi z ri

set_option maxHeartbeats 24000 in
lemma descend {r p q a b j i f : ℕ} {A B J I F : Axis}
    (h : Situation r p q a b j i f) (qt : q<320)
    (va : Placed A 3 a) (vb : Placed B 7 b) (vj : Placed J r j)
    (vi : Placed I p i) (vf : Placed F q f) (depth : ℕ)
    (ok : sweep5 depth A B J I F=true) : False := by
  exact descendScan feasible choice (fun ha hb hj hi hf => alive h qt ha hb hj hi hf) va vb vj vi vf depth ok

lemma placed_from_power {x e L u : ℕ} (p : 1 < x) (g : Grid x e)
    (bound : x^e ≤ 2^L) (test : 2^L < x^(degree x (u+1))) :
    Placed ⟨x,0,u⟩ x e := by
  obtain ⟨t,eq⟩ := on_grid g
  refine ⟨rfl,t,Nat.zero_le _,?_,eq⟩
  have v := (Nat.pow_lt_pow_iff_right p).mp (bound.trans_lt test)
  change t ≤ u
  by_contra! h
  exact v.not_ge ((grid_rise (x:=x) h).trans_eq eq)

lemma broad_grid {x u : ℕ} (hn : 3 < x) : 6*(u+1) ≤ degree x u := by
  unfold degree
  split_ifs <;> omega

end SevenSupport

/- The initial certificate contains each vector allowed in the original problem. -/

namespace SevenSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

lemma sweep_empty {r p q a b j i f : ℕ} (h : Situation r p q a b j i f)
    (qt : q<320) (verified : clear5 r p q=true) : False := by
  have rank := compact_rank h qt
  have earlier4 := earlier (3^a) (7^b) (r^j) (p^i)
  have lim (d : ℕ) (lo : d < 4) : 2^(164*2^d) ≤ (2:ℕ)^1312 :=
    Nat.pow_le_pow_right (by decide)
      ((Nat.mul_le_mul_left 164 (Nat.pow_le_pow_right (by decide : 0 < 2)
        (show d ≤ 3 by omega))).trans (by decide))
  have asmall := (rank _ (Or.inl rfl)).trans (lim _ earlier4.1)
  have bsmall := (rank _ (Or.inr (Or.inl rfl))).trans (lim _ earlier4.2.1)
  have jsmall := (rank _ (Or.inr (Or.inr (Or.inl rfl)))).trans (lim _ earlier4.2.2.1)
  have ismall := (rank _ (Or.inr (Or.inr (Or.inr rfl)))).trans (lim _ earlier4.2.2.2.1)
  have hr := h.hr
  have hp := h.hp
  have hq := h.hq
  have fs : q^f ≤ 2^2560 := by
    have pr : 0 < r := by omega
    have pp : 0 < p := by omega
    apply le_trans _ (boxed h qt).le
    have c3 : 0 < 3^a := Nat.pow_pos (by decide)
    have c7 : 0 < 7^b := Nat.pow_pos (by decide)
    have cr : 0 < r^j := Nat.pow_pos pr
    have cp : 0 < p^i := Nat.pow_pos pp
    exact Nat.le_mul_of_pos_left (q^f) (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos c3 c7) cr) cp)
  have jcap {x : ℕ} (hx : 11 ≤ x) : 2^1312 < x^degree x (63+1) :=
    (by decide +kernel : 2^1312 < 11^(6*(63+1+1))).trans_le ((Nat.pow_le_pow_left hx _).trans
      (Nat.pow_le_pow_right (by omega) (broad_grid (by omega))))
  have fcap : 2^2560 < q^degree q (108+1) :=
    (by decide +kernel : 2^2560 < 17^(6*(108+1+1))).trans_le ((Nat.pow_le_pow_left hq _).trans
      (Nat.pow_le_pow_right (by omega) (broad_grid (by omega))))
  change sweep5 90 ⟨3,0,208⟩ ⟨7,0,39⟩ ⟨r,0,63⟩ ⟨p,0,63⟩ ⟨q,0,108⟩ = true at verified
  exact descend (A:=⟨3,0,208⟩) (B:=⟨7,0,39⟩) (J:=⟨r,0,63⟩)
    (I:=⟨p,0,63⟩) (F:=⟨q,0,108⟩) h qt
    (placed_from_power (by decide) h.ga asmall (u:=208) (by decide +kernel))
    (placed_from_power (by decide) h.gb bsmall (u:=39) (by decide +kernel))
    (placed_from_power (by omega) h.gj jsmall (jcap hr))
    (placed_from_power (by omega) h.gi ismall (jcap (by omega)))
    (placed_from_power (by omega) h.gf fs fcap) 90 verified

end SevenSupport

namespace SevenSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

lemma make_situation {r p q a b j i f : ℕ} (pairs : Pair r p)
    (hr : 11 ≤ r) (rp : r < p) (pq : p < q) (r0 : r.Prime) (p0 : p.Prime) (q0 : q.Prime)
    (ex : ¬ (r=17 ∧ p=19 ∧ q=53)) (wide : Abundant r p q) (alt : Unlimited r p ∨ q < 320)
    (ap : 0 < a) (a4 : 4 ∣ a) (bl : 12 ≤ b) (b12 : 12 ∣ b)
    (jl : 8 ≤ j) (j4 : 4 ∣ j) (jm : j%12=0 ∨ j%12=8 ∧ r%9≠7)
    (il : 8 ≤ i) (i4 : 4 ∣ i) (im : i%12=0 ∨ i%12=8 ∧ p%9≠7)
    (fl : 8 ≤ f) (f4 : 4 ∣ f) (fm : f%12=0 ∨ f%12=8 ∧ q%9≠7)
    (v : ((a/2+1)*(b/2+1)*(j/2+1)*(i/2+1)*(f/2+1))%8 = 1)
    (size : argument r p q a b j i f < 2^6656)
    (bd : argument r p q a b j i f ≤ (price r p a b j i f*(q-1)^2)^31)
    (th : Threshold r p q a b j i f) (eq : Equation r p q a b j i f) :
    Situation r p q a b j i f := by
  have gb : Grid 7 b := ⟨by omega,by omega,Or.inr (Or.inl (by omega))⟩
  have gj : Grid r j := ⟨jl,j4,Or.inr jm⟩
  have gi : Grid p i := ⟨il,i4,Or.inr im⟩
  have gf : Grid q f := ⟨fl,f4,Or.inr fm⟩
  obtain ⟨ga,_,_,hp,hq⟩ := initial_bounds hr rp pq p0 q0 eq ap a4 gb gj gi gf
  exact ⟨hr,hp,hq,rp,pq,r0,p0,q0,pairs,alt,ex,wide,ga,gb,gj,gi,gf,bl,b12,v,
    size,bd,th,eq⟩

end SevenSupport

/- The last prime is determined by the four prefix exponents and the final exponent. -/

namespace SevenSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ed939af22be439c6938c9f09b60c04cd2819d8f1/proofs/OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1.H1.R1.H1.lean
-- Credit: @a458312
lemma odd_moment {p e : ℕ} (po : Odd p) (h : 4 ∣ e) : Odd (moment p (e+1)) := by
  have g : Even (geom p 4) := by
    simp only [geom,sum_range_succ,sum_range_zero,zero_add]
    exact (((show Odd (p^0) from po.pow).add_odd (show Odd (p^1) from po.pow)).add_odd (show Odd (p^2) from po.pow)).add_odd (show Odd (p^3) from po.pow)
  have a : Even (moment p 4) := by
    simp only [moment,sum_range_succ,sum_range_zero,zero_add]
    have o₁ : Odd (p^0*(0+1)) := (show Odd (p^0) from po.pow).mul odd_one
    have e₂ := (show Even (1+1:ℕ) by decide).mul_left (p^1)
    have o₃ := (show Odd (p^2) from po.pow).mul (show Odd (2+1:ℕ) by decide)
    have e₄ := (show Even (3+1:ℕ) by decide).mul_left (p^3)
    exact ((o₁.add_even e₂).add_odd o₃).add e₄
  obtain ⟨k,rfl⟩ := h
  induction k with
  | zero => simp [moment]
  | succ k ih =>
    have h : moment p (4*k+1+4) = moment p (4*k+1) +
        p^(4*k+1)*(moment p 4+(4*k+1)*geom p 4) :=
      (OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1.append_sums p (4*k+1) 4).2
    rw [show 4*(k+1)+1 = (4*k+1)+4 by omega, h]
    exact ih.add_even ((a.add (g.mul_left _)).mul_left _)

lemma high_mod {p e a b z : ℕ} (hp : 3 ≤ p)
    (h : a*moment p (e+1)+b*geom p (e+1)=2*z*scale p e) :
    (a+b)%p^e = (p*b)%p^e := by
  obtain ⟨ca,cb⟩ := closed hp e
  have h₁ := congrArg (fun t : ℕ => a*t) ca
  have h₂ := congrArg (fun t : ℕ => b*t) cb
  have h₃ := congrArg (fun t : ℕ => (p-1)^2*t) h
  have h₄ := congrArg (fun t : ℕ => t*b) (Nat.sub_add_cancel (show 1 ≤ p by omega))
  unfold scale at h₃
  have eq : a+b+p^e*(a*(p*((e+1)*(p-1)-1))+b*(p*(p-1))) =
      p*b+p^e*(2*z*(e+1)*(p-1)^2) := by
    linarith only [h₁,h₂,h₃,h₄]
  simpa only [Nat.add_mul_mod_self_left] using congrArg (fun t : ℕ => t % p^e) eq

lemma last_prime {p e a b z : ℕ} (hp : 3 ≤ p) (he : 0 < e) (ha : 0 < a)
    (h : (a*moment p (e+1)+b*geom p (e+1))=2*(z*scale p e)) :
    let T := (e+1)*(2*z)-((e+1)*a+b)
    0 < T ∧ p=(e*a+b-1)/T+1 ∧ (a+b)%p^e = (p*b)%p^e := by
  have eq : (2*z)*(p^e*(e+1)) =
      a*(∑ j ∈ range (e+1),p^j*(j+1)) + b*(∑ j ∈ range (e+1),p^j) := by
    unfold scale moment geom at h
    linarith only [h]
  have u := OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1_H3_R1.force_last (show 1 < p by omega) ha he eq
  rw [← mul_assoc 2 z] at h
  exact ⟨u.1,u.2,high_mod hp h⟩

lemma brief {k x p g : ℕ} (hk : 0 < k) (hp : 3 ≤ p) (hg : 4 ≤ g)
    (h : ∀ t : ℕ, t ≤ x → t ≤
      k*(if t ≤ p then 1 else if t ≤ p^g then p^2 else p^g)) :
    x ≤ k^3 ∧ x ≤ (k*p)^2 := by
  have a := h x le_rfl
  by_cases sm : x ≤ p
  · rw [if_pos sm,mul_one] at a
    have q : k ≤ k^3 := by simpa using Nat.pow_le_pow_right hk (show 1 ≤ 3 by decide)
    have u : k ≤ (k*p)^2 := by
      have g := Nat.le_mul_of_pos_right k (by omega : 0 < p)
      rw [pow_two]; exact g.trans (Nat.le_mul_of_pos_right _ (by positivity))
    exact ⟨a.trans q,a.trans u⟩
  have b := h p (le_of_not_ge sm)
  rw [if_pos le_rfl,mul_one] at b
  rw [if_neg sm] at a
  split at a
  · constructor
    · rw [pow_succ' k 2]
      exact a.trans (Nat.mul_le_mul_left k (Nat.pow_le_pow_left b 2))
    · rw [mul_pow]
      exact a.trans (Nat.mul_le_mul_right _ (by rw [pow_two]; exact Nat.le_mul_of_pos_right _ hk))
  rename_i hx
  have c := h (p^g) (le_of_not_ge hx)
  have pp : p < p^g := by
    simpa only [pow_one] using Nat.pow_lt_pow_right (show 1 < p by omega)
      (show 1 < g by omega)
  rw [if_neg pp.not_ge,if_pos le_rfl] at c
  have le : p^2 ≤ k := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < p^2 by positivity)
    rw [← pow_add]
    exact (Nat.pow_le_pow_right (by omega) hg).trans c
  have z := a.trans (Nat.mul_le_mul_left k c)
  constructor
  · exact (z.trans (Nat.mul_le_mul_left k (Nat.mul_le_mul_left _ le))).trans_eq (by ring)
  · exact z.trans_eq (by ring)

lemma fit {x y z a b c d p : ℕ} (h : (p-1)*(18*z) ≤ p*(9*x+y))
    (hx : x*d ≤ a*z) (hy : y*c ≤ b*z) (hp : 3 ≤ p) (hz : 0 < z) :
    p*(18*c*d-(9*a*c+b*d)) ≤ 18*c*d := by
  by_cases lo : 18*c*d ≤ 9*a*c+b*d
  · rw [Nat.sub_eq_zero_of_le lo,mul_zero]
    exact Nat.zero_le _
  have sub := Nat.sub_add_cancel (le_of_not_ge lo)
  have ps := Nat.sub_add_cancel (show 1 ≤ p by omega)
  apply Nat.le_of_mul_le_mul_right _ hz
  linarith only [Nat.mul_le_mul_right (c*d) h,Nat.mul_le_mul_right (p*c) hx,
    Nat.mul_le_mul_right (p*d) hy,congrArg (fun t : ℕ => t*(p*z)) sub,
    congrArg (fun t : ℕ => t*(18*z*c*d)) ps]

end SevenSupport

/- Four prescribed prime powers leave only a one-dimensional test. -/

namespace SevenSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

def prodM (r p a b j i : ℕ) :=
  moment 3 (a+1)*moment 7 (b+1)*moment r (j+1)*moment p (i+1)

def prodG (r p a b j i : ℕ) :=
  geom 3 (a+1)*geom 7 (b+1)*geom r (j+1)*geom p (i+1)

def prodS (r p a b j i : ℕ) :=
  scale 3 a*scale 7 b*scale r j*scale p i

lemma ceiling {r p q a b j i f : ℕ} (h : Situation r p q a b j i f) :
    let x := prodM r p a b j i
    let y := prodG r p a b j i
    let z := prodS r p a b j i
    0 < x ∧ Odd x ∧ y ≤ z ∧ x < 2*z ∧ (q-1)*(18*z) ≤ q*(9*x+y) := by
  let x := prodM r p a b j i
  let y := prodG r p a b j i
  let z := prodS r p a b j i
  have aux {w e : ℕ} (hw : 3 ≤ w) (ho : Odd w) (he : Grid w e) :
      Odd (moment w (e+1)) ∧ geom w (e+1) ≤ scale w e :=
    ⟨odd_moment ho he.2.1,(coarse hw ((by decide : 0 < 8).trans_le he.1)).2.2⟩
  have hr := h.hr
  have hp := h.hp
  have hq := h.hq
  have a1 := aux (by decide) (by decide) h.ga
  have b1 := aux (by decide) (by decide) h.gb
  have j1 := aux (by omega) (h.r0.odd_of_ne_two (by omega)) h.gj
  have i1 := aux (by omega) (h.p0.odd_of_ne_two (by omega)) h.gi
  have odd : Odd x := ((a1.1.mul b1.1).mul j1.1).mul i1.1
  have lim : y ≤ z :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul a1.2 b1.2) j1.2) i1.2
  have t : 3 ≤ q := by omega
  have zero : x*moment q (f+1) + y*geom q (f+1) = 2*(z*scale q f) := h.eq
  have full := edge t le_rfl h.gf.1
  have sm := (coarse t ((by decide : 0<8).trans_le h.gf.1)).1
  refine ⟨odd.pos,odd,lim,?_,?_⟩
  · change x < 2*z
    apply Nat.lt_of_mul_lt_mul_right (a := scale q f)
    have lo := Nat.mul_lt_mul_of_pos_left sm odd.pos
    linarith only [lo,zero,Nat.zero_le (y*geom q (f+1))]
  · change (q-1)*(18*z) ≤ q*(9*x+y)
    apply Nat.le_of_mul_le_mul_right _ (scale_pos t f)
    linarith only [congrArg (fun w : ℕ => 9*(q-1)*w) zero,
      Nat.mul_le_mul_left (9*x) full.1,
      Nat.mul_le_mul_left y full.2]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ed939af22be439c6938c9f09b60c04cd2819d8f1/proofs/OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1.H1.R1.H1.lean
-- Credit: @a458312
lemma last_data {x y z p g : ℕ} (hp : 3 ≤ p) (oddP : Odd p) (hg : 8 ≤ g)
    (odd : Odd x) (lim : y ≤ z) (lt : x < 2*z)
    (ht : x*moment p (g+1)+y*geom p (g+1)=2*(z*scale p g)) :
    let v := (g+1)*(2*z)-((g+1)*x+y)
    0 < v ∧ p=(g*x+y-1)/v+1 ∧ (x+y)%p^8=(p*y)%p^8 ∧
      p^(g-1)<2*z ∧ 8*x ≤ 9*(2*z-x)*p := by
  let v := (g+1)*(2*z)-((g+1)*x+y)
  obtain ⟨hv,base,hit⟩ := last_prime hp (by omega : 0 < g) odd.pos ht
  change 0 < v at hv
  change p = (g*x+y-1)/v+1 at base
  have dv := pow_dvd_pow p hg
  refine ⟨hv,base,?_,?_,?_⟩
  · rw [← Nat.mod_mod_of_dvd _ dv,hit,Nat.mod_mod_of_dvd _ dv]
  · by_contra! hle
    have le : p*(2*z) ≤ p^g := by
      have l := Nat.mul_le_mul_left p hle
      rwa [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ g)] at l
    have uu : x+y < p^g := by
      have l := Nat.mul_le_mul_right (2*z) hp
      omega
    have vv : p*y < p^g :=
      (Nat.mul_lt_mul_of_pos_left (show y < 2*z by omega) (by omega : 0 < p)).trans_le le
    rw [Nat.mod_eq_of_lt uu,Nat.mod_eq_of_lt vv] at hit
    have eq : x=(p-1)*y := by
      have a := congrArg (fun t : ℕ => t*y) (Nat.sub_add_cancel (show 1 ≤ p by omega))
      linarith only [a,hit]
    have oddp := Nat.odd_iff.mp oddP
    have ev := (show Even (p-1) by rw [Nat.even_iff];omega).mul_right y
    rw [eq] at odd
    exact (Nat.not_odd_iff_even.mpr ev) odd
  · have lo : g*x ≤ p*v := by
      have fac := (Nat.div_lt_iff_lt_mul hv).mp (show (g*x+y-1)/v < p by omega)
      omega
    have up : v ≤ (g+1)*(2*z-x) := by
      unfold v
      rw [Nat.mul_sub]
      omega
    have cut := lo.trans (Nat.mul_le_mul_left p up)
    apply Nat.le_of_mul_le_mul_left _ (show 0 < g+1 by omega)
    linarith only [cut,Nat.mul_le_mul_right x hg]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ed939af22be439c6938c9f09b60c04cd2819d8f1/proofs/OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1.H1.R1.H1.lean
-- Credit: @a458312
def screen (a b c g r : ℕ) : Bool :=
  let v := (g+1)*(2*c)-((g+1)*a+b)
  let p := (g*a+b-1)/v+1
  v == 0 || Nat.ble p r || (a+b)%(p^8) != (p*b)%(p^8)

lemma start_index {a g : ℕ} (h : (a*(g/2+1))%8=1) (h4 : 4 ∣ g) (hg : 8 ≤ g) :
    8+(2*a+6)%16 ≤ g ∧ (8+(2*a+6)%16)%16 = g%16 := by
  have inv : ∀ i j : Fin 8, i.val*j.val%8=1 → i.val=j.val := by decide
  have a8 : a%8 = (g/2+1)%8 :=
    inv ⟨a%8,by omega⟩ ⟨(g/2+1)%8,by omega⟩ (by
      dsimp only
      rwa [← Nat.mul_mod])
  omega

end SevenSupport

/- Only one residue class modulo sixteen needs to be tested for the exponent of q. -/

namespace SevenSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

def offset (a b j i : ℕ) := 8+(2*((a/2+1)*(b/2+1)*(j/2+1)*(i/2+1))+6)%16

lemma last_limit {r p q a b j i f : ℕ} (h : Situation r p q a b j i f) (qt : 320 ≤ q) :
    f < 832 := by
  have up : q^f < 2^6656 := by
    refine lt_of_le_of_lt ?_ (full_size h)
    have c3 : 0 < 3^a := Nat.pow_pos (by decide)
    have c7 : 0 < 7^b := Nat.pow_pos (by decide)
    have cr : 0 < r^j := Nat.pow_pos h.r0.pos
    have cp : 0 < p^i := Nat.pow_pos h.p0.pos
    exact Nat.le_mul_of_pos_left (q^f) (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos c3 c7) cr) cp)
  have pl := (Nat.pow_le_pow_left ((by decide : 2^8 ≤ 320).trans qt) f).trans_lt up
  rw [←pow_mul] at pl
  have w := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp pl
  omega

lemma Placed.pinned {s : Axis} {x e : ℕ} (h : Placed s x e)
    (h0 : 3 ≤ x) (h1 : s.l=s.u) :
    s.low = e ∧ s.m0 = moment x (e+1) ∧ s.g0 = geom x (e+1) ∧ s.small = scale x e := by
  obtain ⟨rfl,z,v,w,rfl⟩ := h
  have ze : z=s.l := by omega
  subst z
  have t := s.low_eq h0
  exact ⟨rfl,t.2,t.1,by change s.bottom*(s.low+1)=(s.low+1)*s.bottom;rw [mul_comm]⟩

end SevenSupport

/- Branch and bound for the four remaining coordinates. -/

namespace SevenSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

def maximumF (v : ℕ) :=
  if 2*v ≤ 2^512 then 64 else if 2*v ≤ 2^1024 then 128 else if 2*v ≤ 2^2048 then 256
  else if 2*v ≤ 2^4096 then 512 else 831

def covers (cost t drop top : ℕ) : Bool :=
  if t ≤ cost then true else
  if t ≤ cost^3 then
    if drop = 0 then true else
    let u := top/drop
    decide (t ≤ cost*u^2) || (decide (320^8 < t) && decide (t ≤ (cost*u)^2))
  else false

def bill (a b j i : Axis) (bound drop top t : ℕ) :=
  covers (bound*a.fee t*b.fee t*j.fee t*i.fee t) t drop top

def gate4 (a b j i : Axis) : Bool :=
  let u := a.small*b.small*j.small*i.small
  let v := a.large*b.large*j.large*i.large
  let top := 18*u*v
  let x := a.m0*b.m0*j.m0*i.m0
  let y := a.m1*b.m1*j.m1*i.m1
  let g := a.g0*b.g0*j.g0*i.g0
  let drop := top-(9*y*u+g*v)
  let bound := 15*(a.high+1)*(b.high+1)*(j.high+1)*(i.high+1)*(maximumF v + 1)
  decide (x<2*u) && decide (320*drop≤top) &&
  bill a b j i bound drop top a.bottom && bill a b j i bound drop top b.bottom &&
  bill a b j i bound drop top j.bottom && bill a b j i bound drop top i.bottom

def pick4 (a b j i : Axis) : ℕ :=
  let s := max (max (max a.score b.score) j.score) i.score
  if s=a.score then 0 else if s=b.score then 1 else if s=j.score then 2 else 3

def pin4 (a b j i : Axis) : Bool :=
  a.l==a.u && b.l==b.u && j.l==j.u && i.l==i.u

def scan4 (gate pin exit : Axis → Axis → Axis → Axis → Bool)
    (pick : Axis → Axis → Axis → Axis → ℕ) : ℕ → Axis → Axis → Axis → Axis → Bool :=
  Nat.rec (motive:= fun _ => Axis → Axis → Axis → Axis → Bool)
    (fun _ _ _ _ => false)
    (fun _ run a b j i =>
      if gate a b j i then
        if pin a b j i then exit a b j i else
        match pick a b j i with
        | 0 => run a.left b j i && run a.right b j i
        | 1 => run a b.left j i && run a b.right j i
        | 2 => run a b j.left i && run a b j.right i
        | _ => run a b j i.left && run a b j i.right
      else true)

end SevenSupport

/- Cost of the fifth prime and its power, tested at an arbitrary earlier threshold. -/

namespace SevenSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

lemma maxF_ok {q f z v : ℕ} (hq : 320 ≤ q) (hf : f<832)
    (pq : q^(f-1)<2*z) (bd : z ≤ v) : f ≤ maximumF v := by
  have aux {w : ℕ} (t : 2*v ≤ 2^(8*w)) : f ≤ w := by
    have r := (Nat.pow_le_pow_left (show 2^8 ≤ q by omega) (f-1)).trans_lt
      (pq.trans_le ((Nat.mul_le_mul_left 2 bd).trans t))
    rw [←pow_mul] at r
    have h := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp r
    omega
  unfold maximumF
  split
  · exact aux (w:=64) (by assumption)
  split
  · exact aux (w:=128) (by assumption)
  split
  · exact aux (w:=256) (by assumption)
  split
  · exact aux (w:=512) (by assumption)
  omega

lemma covers_ok {k x q f drop top : ℕ} (hp : 320 ≤ q) (hg : 8 ≤ f)
    (lim : q*drop ≤ top)
    (h : ∀ t : ℕ, t ≤ x → t ≤
      k*(if t ≤ q then 1 else if t ≤ q^f then q^2 else q^f)) :
    covers k x drop top = true := by
  unfold covers
  split
  · rfl
  rename_i hsm
  have hk : 0 < k := by
    have r := h x le_rfl
    by_contra! hle
    rw [show k=0 by omega,zero_mul] at r
    omega
  obtain ⟨cube,b⟩ := brief hk (by omega : 3 ≤ q) (by omega : 4 ≤ f) h
  rw [if_pos cube]
  split
  · rfl
  rename_i nonzero
  have uq := (Nat.le_div_iff_mul_le (by omega : 0 < drop)).mpr lim
  dsimp only
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  by_cases a : x ≤ q^f
  · left
    have r := h x le_rfl
    by_cases v : x ≤ q
    · rw [if_pos v,mul_one] at r
      exact False.elim (hsm r)
    rw [if_neg v,if_pos a] at r
    exact r.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left uq 2))
  right
  exact ⟨((Nat.pow_le_pow_left hp 8).trans
    (Nat.pow_le_pow_right (by omega) hg)).trans_lt (lt_of_not_ge a),
    b.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left k uq) 2)⟩

lemma Placed.mono {s : Axis} {x e : ℕ} (w : Placed s x e) (hp : 3 ≤ x) :
    scale x e ≤ s.large := by
  obtain ⟨rfl,z⟩ := w
  have b := (Axis.bounds z).2
  unfold scale Axis.large Axis.top
  rw [mul_comm (s.x^s.high)]
  exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) b)

lemma Placed.cost {s : Axis} {x e t : ℕ} (w : Placed s x e)
    (hp : 3 ≤ x) (ep : 8 ≤ e) {v : ℕ} (le : v ≤ t) :
    denom x e v ≤ (s.high+1)*s.fee t := by
  have z := (w.data hp ep).2.2.2.2.2 v
  apply z.trans
  apply Nat.mul_le_mul_left
  unfold Axis.fee
  split
  · rw [if_pos (by omega)]
  split
  · have xx := w.atBase
    have he := (Axis.bounds w.atIndex).2
    exact (Nat.pow_le_pow_left (Nat.sub_le _ _) 2).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  exact le_rfl

end SevenSupport

/- Admissible points can never be discarded by the four-axis gate. -/

namespace SevenSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

lemma fifth_fee {q f m : ℕ} (h : f ≤ m) (t : ℕ) :
    denom q f t ≤ (m+1)*(if t ≤ q then 1 else if t ≤ q^f then q^2 else q^f) := by
  unfold denom scale
  split
  · rw [mul_one]
    omega
  split
  · exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (Nat.sub_le _ _) 2)
  exact Nat.mul_le_mul_right _ (by omega)

set_option maxHeartbeats 600000 in
lemma bill_ok {r p q a b j i f m drop top : ℕ} {A B J I : Axis}
    (h : Situation r p q a b j i f) (qt : 320 ≤ q)
    (va : Placed A 3 a) (vb : Placed B 7 b) (vj : Placed J r j)
    (vi : Placed I p i) (fm : f ≤ m) (lim : q*drop ≤ top)
    (t : ℕ) (u : t ≤ 3^a ∨ t ≤ 7^b ∨ t ≤ r^j ∨ t ≤ p^i) :
    bill A B J I (15*(A.high+1)*(B.high+1)*(J.high+1)*(I.high+1)*(m+1)) drop top t=true := by
  have hr := h.hr
  have hp := h.hp
  apply covers_ok qt h.gf.1 lim
  intro v hv
  have up : v ≤ 3^a ∨ v ≤ 7^b ∨ v ≤ r^j ∨ v ≤ p^i ∨ v ≤ q^f := by
    rcases u with u|u|u|u
    · exact Or.inl (hv.trans u)
    · exact Or.inr (Or.inl (hv.trans u))
    · exact Or.inr (Or.inr (Or.inl (hv.trans u)))
    exact Or.inr (Or.inr (Or.inr (Or.inl (hv.trans u))))
  have d := Nat.mul_le_mul_left 15 (Nat.mul_le_mul (va.cost (by decide) h.ga.1 hv)
    (Nat.mul_le_mul (vb.cost (by decide) h.gb.1 hv)
    (Nat.mul_le_mul (vj.cost (by omega) h.gj.1 hv)
    (Nat.mul_le_mul (vi.cost (by omega) h.gi.1 hv) (fifth_fee (q:=q) fm v)))))
  exact (h.thresh v up).trans (d.trans_eq (by ring))

lemma smaller_cut {x z a c : ℕ} (lt : x < 2*z)
    (hc : 0 < c) (a0 : z*a ≤ c*x) : a<2*c := by
  apply Nat.lt_of_mul_lt_mul_left (a:=z)
  exact a0.trans_lt ((Nat.mul_lt_mul_of_pos_left lt hc).trans_eq (by ring))

lemma Placed.small_pos {s : Axis} {x e : ℕ} (w : Placed s x e) (hp : 3 ≤ x) :
    0 < s.small := by
  have c := w.atBase
  exact Nat.mul_pos (Nat.pow_pos (by omega : 0 < s.x)) (Nat.succ_pos _)

lemma swap_mul {x y a b : ℕ} (h : x*y ≤ a*b) : y*x ≤ b*a := by
  rwa [mul_comm y,mul_comm b]

set_option maxHeartbeats 700000 in
lemma gate_ok {r p q a b j i f : ℕ} {A B J I : Axis}
    (h : Situation r p q a b j i f) (qt : 320 ≤ q)
    (va : Placed A 3 a) (vb : Placed B 7 b) (vj : Placed J r j)
    (vi : Placed I p i) : gate4 A B J I = true := by
  have hr : 3 ≤ r := (by decide : 3≤11).trans h.hr
  have hp : 3 ≤ p := (by decide : 3≤13).trans h.hp
  have hq : 3 ≤ q := by omega
  obtain ⟨a1,_,a3,a4,a5,_⟩ := va.data (by decide) h.ga.1
  obtain ⟨b1,_,b3,b4,b5,_⟩ := vb.data (by decide) h.gb.1
  obtain ⟨j1,_,j3,j4,j5,_⟩ := vj.data hr h.gj.1
  obtain ⟨i1,_,i3,i4,i5,_⟩ := vi.data hp h.gi.1
  have pp := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
    (scale_pos (by decide : 3 ≤ 3) a) (scale_pos (by decide : 3 ≤ 7) b))
      (scale_pos hr j)) (scale_pos hp i)
  have pl := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
    (va.small_pos (by decide)) (vb.small_pos (by decide))) (vj.small_pos hr)) (vi.small_pos hp)
  obtain ⟨_,odd,lim,lt,ratio⟩ := ceiling h
  have z := smaller_cut lt pl (stack (stack (stack a1 b1) j1) i1)
  have bound := fit ratio (swap_mul (stack (stack (stack a3 b3) j3) i3))
    (swap_mul (stack (stack (stack a4 b4) j4) i4)) hq pp
  have c := (Nat.mul_le_mul_right _ qt).trans bound
  have l := (last_data hq (h.q0.odd_of_ne_two (by omega)) h.gf.1 odd lim lt h.eq).2.2.2.1
  have fm := maxF_ok qt (last_limit h qt) l
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (va.mono (by decide)) (vb.mono (by decide))) (vj.mono hr)) (vi.mono hp))
  have fee := bill_ok h qt va vb vj vi fm bound
  unfold gate4
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨z,c⟩,fee _ (Or.inl a5)⟩,fee _ (Or.inr (Or.inl b5))⟩,
    fee _ (Or.inr (Or.inr (Or.inl j5)))⟩,fee _ (Or.inr (Or.inr (Or.inr i5)))⟩

end SevenSupport

/- Recursion invariant and extraction of a rejection for any proved cell. -/

namespace SevenSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

lemma descend4 {r p a b j i : ℕ} {A B J I : Axis}
    (gate pin exit : Axis → Axis → Axis → Axis → Bool) (pick : Axis → Axis → Axis → Axis → ℕ)
    (valid : ∀ {A B J I}, Placed A 3 a → Placed B 7 b → Placed J r j →
      Placed I p i → gate A B J I = true)
    (point : ∀ {A B J I}, Placed A 3 a → Placed B 7 b → Placed J r j →
      Placed I p i → pin A B J I = true → exit A B J I = false)
    (va : Placed A 3 a) (vb : Placed B 7 b) (vj : Placed J r j) (vi : Placed I p i)
    (depth : ℕ) (ok : scan4 gate pin exit pick depth A B J I=true) : False := by
  induction depth generalizing A B J I with
  | zero => exact Bool.false_ne_true ok
  | succ depth ih =>
    let run := scan4 gate pin exit pick depth
    change (if gate A B J I then
      if pin A B J I then exit A B J I else
        match pick A B J I with
        | 0 => run A.left B J I && run A.right B J I
        | 1 => run A B.left J I && run A B.right J I
        | 2 => run A B J.left I && run A B J.right I
        | _ => run A B J I.left && run A B J I.right
      else true)=true at ok
    rw [if_pos (valid va vb vj vi)] at ok
    split at ok
    · rename_i h
      rw [point va vb vj vi h] at ok
      contradiction
    split at ok
    · obtain ⟨le,ri⟩ := Bool.and_eq_true_iff.mp ok
      rcases va.part with z|z
      · exact ih z vb vj vi le
      exact ih z vb vj vi ri
    · obtain ⟨le,ri⟩ := Bool.and_eq_true_iff.mp ok
      rcases vb.part with z|z
      · exact ih va z vj vi le
      exact ih va z vj vi ri
    · obtain ⟨le,ri⟩ := Bool.and_eq_true_iff.mp ok
      rcases vj.part with z|z
      · exact ih va vb z vi le
      exact ih va vb z vi ri
    · obtain ⟨le,ri⟩ := Bool.and_eq_true_iff.mp ok
      rcases vi.part with z|z
      · exact ih va vb vj z le
      exact ih va vb vj z ri

lemma full_axes {r p q a b j i f : ℕ} (h : Situation r p q a b j i f) :
    Placed ⟨3,0,1050⟩ 3 a ∧ Placed ⟨7,0,199⟩ 7 b ∧
    Placed ⟨r,0,323⟩ r j ∧ Placed ⟨p,0,323⟩ p i := by
  have hr := h.hr
  have hp := h.hp
  have c3 : 0 < 3^a := Nat.pow_pos (by decide)
  have c7 : 0 < 7^b := Nat.pow_pos (by decide)
  have cr : 0 < r^j := Nat.pow_pos h.r0.pos
  have cp : 0 < p^i := Nat.pow_pos h.p0.pos
  have cq : 0 < q^f := Nat.pow_pos h.q0.pos
  have z := (Nat.le_mul_of_pos_right _ cq).trans (show 3^a*7^b*r^j*p^i*q^f ≤ 2^6656 from
    (full_size h).le)
  have t := (Nat.le_mul_of_pos_right _ cp).trans z
  have u := (Nat.le_mul_of_pos_right _ cr).trans t
  have w {x : ℕ} (hx : 11 ≤ x) : 2^6656 < x^degree x (323+1) :=
    (by decide +kernel : 2^6656 < 11^(6*(323+1+1))).trans_le ((Nat.pow_le_pow_left hx _).trans
      (Nat.pow_le_pow_right (by omega) (broad_grid (by omega))))
  exact ⟨placed_from_power (by decide) h.ga ((Nat.le_mul_of_pos_right _ c7).trans u) (by decide +kernel),
    placed_from_power (by decide) h.gb ((Nat.le_mul_of_pos_left _ c3).trans u) (by decide +kernel),
    placed_from_power (by omega) h.gj ((Nat.le_mul_of_pos_left _ (Nat.mul_pos c3 c7)).trans t) (w hr),
    placed_from_power (by omega) h.gi ((Nat.le_mul_of_pos_left _
      (Nat.mul_pos (Nat.mul_pos c3 c7) cr)).trans z) (w (by omega))⟩

end SevenSupport

/- If the last power was required to pay an earlier threshold, its exponent has a separate bound. -/

namespace SevenSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

def floorPrime (x u : ℕ) := max 320 (8*x/(9*(2*u-x)))

def low4 (A B J I : Axis) :=
  floorPrime (A.m0*B.m0*J.m0*I.m0) (A.small*B.small*J.small*I.small)

def due (cost t drop top l total : ℕ) :=
  if drop=0 then total else
  if t ≤ cost*(top/drop)^2 then total else cost*l+1

def pay4 (a b j i : Axis) (l : ℕ) :=
  let u := a.small*b.small*j.small*i.small
  let v := a.large*b.large*j.large*i.large
  let top := 18*u*v
  let y := a.m1*b.m1*j.m1*i.m1
  let g := a.g0*b.g0*j.g0*i.g0
  let drop := top-(9*y*u+g*v)
  let bound := 15*(a.high+1)*(b.high+1)*(j.high+1)*(i.high+1)*(maximumF v + 1)
  let cost := fun t => due (bound*a.fee t*b.fee t*j.fee t*i.fee t) t drop top l (2*v)
  min (2*v) (min (min (cost a.bottom) (cost b.bottom)) (min (cost j.bottom) (cost i.bottom)))

def sharp4 (A B J I : Axis) : Bool :=
  let l := low4 A B J I
  gate4 A B J I && decide (l^7 < pay4 A B J I l)

def shortScan (x y z l cap : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive:= fun _ => ℕ → Bool) (fun _ => true)
    (fun _ run a => Nat.ble cap (l^(a-1)) ||
      (((a%12==4) || screen x y z a 319) && run (a+16)))

def final4 (A B J I : Axis) : Bool :=
  let l := low4 A B J I
  shortScan (A.m0*B.m0*J.m0*I.m0) (A.g0*B.g0*J.g0*I.g0)
    (A.small*B.small*J.small*I.small) l (pay4 A B J I l)
    52 (offset A.low B.low J.low I.low)

end SevenSupport

/- An oversized threshold forces a contribution from the entire last prime power. -/

namespace SevenSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

lemma due_bound {k x q f drop top l total : ℕ} (hp : 320 ≤ q) (hg : 8 ≤ f)
    (lim : q*drop ≤ top) (lq : l ≤ q) (lt : l^(f-1)<total)
    (h : ∀ t : ℕ, t ≤ x → t ≤
      k*(if t ≤ q then 1 else if t ≤ q^f then q^2 else q^f)) :
    l^(f-1)<due k x drop top l total := by
  unfold due
  split
  · exact lt
  rename_i nz
  split
  · exact lt
  rename_i hi
  have large : q^f < x := by
    by_contra! hle
    have qq := (Nat.le_div_iff_mul_le (by omega : 0 < drop)).mpr lim
    have r := h x le_rfl
    apply hi
    apply r.trans
    apply Nat.mul_le_mul_left
    split
    · exact Nat.one_le_pow _ _ (by omega)
    exact Nat.pow_le_pow_left qq 2
  have hq : q < q^f :=
    (pow_one q).symm.trans_lt (Nat.pow_lt_pow_right (by omega) (by omega))
  have side := h (q^f) large.le
  rw [if_neg hq.not_ge,if_pos le_rfl] at side
  have narrow : q^(f-2) ≤ k := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<q^2 by positivity)
    rw [←pow_add,Nat.sub_add_cancel (by omega : 2 ≤ f)]
    exact side
  rw [show f-1=(f-2)+1 by omega,pow_succ]
  exact Nat.lt_succ_of_le (Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left lq _).trans narrow))

lemma floorPrime_le {x z a c q : ℕ}
    (lt : x < 2*z) (qt : 320 ≤ q) (hz : 0 < z) (hc : 0 < c)
    (a0 : z*a ≤ c*x) (h : 8*x ≤ 9*(2*z-x)*q) : floorPrime a c ≤ q := by
  have lo := smaller_cut lt hc a0
  apply max_le qt
  apply Nat.div_le_of_le_mul
  apply Nat.le_of_mul_le_mul_left _ hz
  have e := Nat.sub_add_cancel lt.le
  have e' := Nat.sub_add_cancel lo.le
  linarith only [Nat.mul_le_mul_left c h,Nat.mul_le_mul_right 8 a0,
    Nat.mul_le_mul_right (9*q) a0,congrArg (fun w : ℕ => 9*c*q*w) e,
    congrArg (fun w : ℕ => 9*z*q*w) e']

lemma allow_due {r p q a b j i f m drop top l total : ℕ} {A B J I : Axis}
    (h : Situation r p q a b j i f) (qt : 320 ≤ q)
    (va : Placed A 3 a) (vb : Placed B 7 b) (vj : Placed J r j)
    (vi : Placed I p i) (fm : f ≤ m) (lim : q*drop ≤ top)
    (lq : l ≤ q) (lt : l^(f-1)<total)
    (t : ℕ) (u : t ≤ 3^a ∨ t ≤ 7^b ∨ t ≤ r^j ∨ t ≤ p^i) :
    l^(f-1)<due (15*(A.high+1)*(B.high+1)*(J.high+1)*(I.high+1)*(m+1)*
      A.fee t*B.fee t*J.fee t*I.fee t) t drop top l total := by
  have hr := h.hr
  have hp := h.hp
  apply due_bound qt h.gf.1 lim lq lt
  intro v hv
  have up : v ≤ 3^a ∨ v ≤ 7^b ∨ v ≤ r^j ∨ v ≤ p^i ∨ v ≤ q^f := by
    rcases u with u|u|u|u
    · exact Or.inl (hv.trans u)
    · exact Or.inr (Or.inl (hv.trans u))
    · exact Or.inr (Or.inr (Or.inl (hv.trans u)))
    exact Or.inr (Or.inr (Or.inr (Or.inl (hv.trans u))))
  have d := Nat.mul_le_mul_left 15 (Nat.mul_le_mul (va.cost (by decide) h.ga.1 hv)
    (Nat.mul_le_mul (vb.cost (by decide) h.gb.1 hv)
    (Nat.mul_le_mul (vj.cost (by omega) h.gj.1 hv)
    (Nat.mul_le_mul (vi.cost (by omega) h.gi.1 hv) (fifth_fee (q:=q) fm v)))))
  exact (h.thresh v up).trans (d.trans_eq (by ring))

end SevenSupport

/- The additional bound is compatible with every actual solution. -/

namespace SevenSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

set_option maxHeartbeats 850000 in
lemma pay_ok {r p q a b j i f : ℕ} {A B J I : Axis}
    (h : Situation r p q a b j i f) (qt : 320 ≤ q)
    (va : Placed A 3 a) (vb : Placed B 7 b) (vj : Placed J r j)
    (vi : Placed I p i) :
    low4 A B J I ≤ q ∧ (low4 A B J I)^(f-1)<pay4 A B J I (low4 A B J I) := by
  have hr : 3 ≤ r := (by decide : 3≤11).trans h.hr
  have hp : 3 ≤ p := (by decide : 3≤13).trans h.hp
  have hq : 3 ≤ q := by omega
  obtain ⟨a1,_,a3,a4,a5,_⟩ := va.data (by decide) h.ga.1
  obtain ⟨b1,_,b3,b4,b5,_⟩ := vb.data (by decide) h.gb.1
  obtain ⟨j1,_,j3,j4,j5,_⟩ := vj.data hr h.gj.1
  obtain ⟨i1,_,i3,i4,i5,_⟩ := vi.data hp h.gi.1
  have pp := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
    (scale_pos (by decide : 3 ≤ 3) a) (scale_pos (by decide : 3 ≤ 7) b))
      (scale_pos hr j)) (scale_pos hp i)
  have pl := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
    (va.small_pos (by decide)) (vb.small_pos (by decide))) (vj.small_pos hr)) (vi.small_pos hp)
  obtain ⟨_,odd,lim,lt,ratio⟩ := ceiling h
  obtain ⟨_,_,_,l,lo⟩ :=
    last_data hq (h.q0.odd_of_ne_two (by omega)) h.gf.1 odd lim lt h.eq
  have lq : low4 A B J I ≤ q :=
    floorPrime_le lt qt pp pl (stack (stack (stack a1 b1) j1) i1) lo
  have bound := fit ratio (swap_mul (stack (stack (stack a3 b3) j3) i3))
    (swap_mul (stack (stack (stack a4 b4) j4) i4)) hq pp
  have v := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (va.mono (by decide)) (vb.mono (by decide))) (vj.mono hr)) (vi.mono hp)
  have cut := (Nat.pow_le_pow_left lq (f-1)).trans_lt (l.trans_le (Nat.mul_le_mul_left 2 v))
  have fm := maxF_ok qt (last_limit h qt) l v
  have fee := allow_due h qt va vb vj vi fm bound lq cut
  exact ⟨lq,lt_min cut (lt_min
    (lt_min (fee _ (Or.inl a5)) (fee _ (Or.inr (Or.inl b5))))
    (lt_min (fee _ (Or.inr (Or.inr (Or.inl j5)))) (fee _ (Or.inr (Or.inr (Or.inr i5))))))⟩

lemma sharp_ok {r p q a b j i f : ℕ} {A B J I : Axis}
    (h : Situation r p q a b j i f) (qt : 320 ≤ q)
    (va : Placed A 3 a) (vb : Placed B 7 b) (vj : Placed J r j)
    (vi : Placed I p i) : sharp4 A B J I = true := by
  have m := (pay_ok h qt va vb vj vi).2
  have lo : 320 ≤ low4 A B J I := le_max_left _ _
  have g := h.gf.1
  unfold sharp4
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨gate_ok h qt va vb vj vi,(Nat.pow_le_pow_right (by omega) (by omega)).trans_lt m⟩

end SevenSupport

/- Proof of the test used at a singleton. -/

namespace SevenSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

lemma scan_hit {x y z p g l cap : ℕ} (hl : 0 < l) (lt : 319 < p) (hpow : l^(g-1)<cap)
    (hv : 0 < (g+1)*(2*z)-((g+1)*x+y))
    (base : p=(g*x+y-1)/((g+1)*(2*z)-((g+1)*x+y))+1)
    (hit : (x+y)%p^8=(p*y)%p^8) (res : g%12≠4)
    {k a : ℕ} (h : a ≤ g) (hq : a%16=g%16) (hi : g < a+16*k) :
    shortScan x y z l cap k a = false := by
  induction k generalizing a with
  | zero => omega
  | succ k ih =>
    have w := (Nat.pow_le_pow_right hl (Nat.sub_le_sub_right h 1)).trans_lt hpow
    have cut : Nat.ble cap (l^(a-1)) = false :=
      Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp w.not_ge)
    change (Nat.ble cap (l^(a-1)) ||
      (((a%12==4) || screen x y z a 319) && shortScan x y z l cap k (a+16))) = false
    rw [cut,Bool.false_or]
    by_cases v : a=g
    · subst a
      have up : Nat.ble p 319 = false := Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp lt.not_ge)
      have no : screen x y z g 319 = false := by
        unfold screen
        dsimp only
        rw [← base,up,hit]
        simp [hv.ne']
      simp [no,res]
    rw [ih (a:=a+16) (by omega) (by omega) (by omega),Bool.and_false]

lemma fail_final {r p q a b j i f : ℕ} {A B J I : Axis}
    (h : Situation r p q a b j i f) (qt : 320 ≤ q)
    (va : Placed A 3 a) (vb : Placed B 7 b) (vj : Placed J r j)
    (vi : Placed I p i) (pin : pin4 A B J I = true) : final4 A B J I = false := by
  have hr := h.hr
  have hp := h.hp
  have hq : 3 ≤ q := by omega
  obtain ⟨_,odd,lim,lt,_⟩ := ceiling h
  obtain ⟨hv,base,hit,_,_⟩ :=
    last_data hq (h.q0.odd_of_ne_two (by omega)) h.gf.1 odd lim lt h.eq
  have he := h.gf.2.2
  have res : f%12≠4 := by omega
  have hb := last_limit h qt
  have l : 320 ≤ low4 A B J I := le_max_left _ _
  have ⟨lo,eq⟩ := start_index h.parity h.gf.2.1 h.gf.1
  have pay := (pay_ok h qt va vb vj vi).2
  simp only [pin4,Bool.and_eq_true,beq_iff_eq] at pin
  obtain ⟨a1,a2,a3,a4⟩ := va.pinned (by decide) pin.1.1.1
  obtain ⟨b1,b2,b3,b4⟩ := vb.pinned (by decide) pin.1.1.2
  obtain ⟨j1,j2,j3,j4⟩ := vj.pinned (by omega) pin.1.2
  obtain ⟨i1,i2,i3,i4⟩ := vi.pinned (by omega) pin.2
  unfold final4
  dsimp only
  rw [a1,a2,a3,a4,b1,b2,b3,b4,j1,j2,j3,j4,i1,i2,i3,i4]
  unfold offset
  exact scan_hit (by omega) (by omega) pay hv base hit res lo eq (by omega)

def Empty4 (r p : ℕ) (A B J I : Axis) : Prop :=
  ∀ {q a b j i f}, Situation r p q a b j i f → 320 ≤ q →
    Placed A 3 a → Placed B 7 b → Placed J r j → Placed I p i → False

end SevenSupport

/- Pasting two adjacent intervals along any one of the four coordinates. -/

namespace SevenSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

lemma joinA {r p : ℕ} {A B J I : Axis}
    (l : Empty4 r p A.left B J I) (w : Empty4 r p A.right B J I) :
    Empty4 r p A B J I := by
  intro q a b j i f h qt va vb vj vi
  rcases va.part with t|t
  · exact l h qt t vb vj vi
  exact w h qt t vb vj vi

lemma joinB {r p : ℕ} {A B J I : Axis}
    (l : Empty4 r p A B.left J I) (w : Empty4 r p A B.right J I) :
    Empty4 r p A B J I := by
  intro q a b j i f h qt va vb vj vi
  rcases vb.part with t|t
  · exact l h qt va t vj vi
  exact w h qt va t vj vi

lemma joinJ {r p : ℕ} {A B J I : Axis}
    (l : Empty4 r p A B J.left I) (w : Empty4 r p A B J.right I) :
    Empty4 r p A B J I := by
  intro q a b j i f h qt va vb vj vi
  rcases vj.part with t|t
  · exact l h qt va vb t vi
  exact w h qt va vb t vi

lemma joinI {r p : ℕ} {A B J I : Axis}
    (l : Empty4 r p A B J I.left) (w : Empty4 r p A B J I.right) :
    Empty4 r p A B J I := by
  intro q a b j i f h qt va vb vj vi
  rcases vi.part with t|t
  · exact l h qt va vb vj t
  exact w h qt va vb vj t

end SevenSupport

/- More bounds on the last exponent in the fourth-power case. -/

/- Joint lower and upper tests for a single exponent in the fifth power. -/
namespace SevenSupport
open Finset

/-- If the estimate at x cannot be paid before the fifth power, the
threshold at that fifth power must itself be affordable. -/
def cutoff (l u m k x : ℕ) :=
  if x ≤ k*(m+1)*u^2 then l^34 else k

def Pays (l u f cap need : ℕ) : Prop :=
  need < (f+1)*u^f ∧
  ∀ j : ℕ, 8 ≤ j → j ≤ 36 → j ≤ f → l^(j-2) ≤ cap*(j+1)

lemma shorter {l k f : ℕ} (hl : 2 ≤ l)
    (b : l^(f-2) ≤ k*(f+1)) (j : ℕ) (hj : 8 ≤ j) (jf : j ≤ f) :
    l^(j-2) ≤ k*(j+1) := by
  induction f,jf using Nat.le_induction with
  | base => exact b
  | succ f h ih =>
    apply ih
    have e : f+1-2 = f-2+1 := by omega
    rw [e,pow_succ] at b
    apply Nat.le_of_mul_le_mul_right _ (show 0<l by omega)
    apply b.trans
    rw [mul_assoc]
    apply Nat.mul_le_mul_left
    have := Nat.mul_le_mul_left (f+1) hl
    omega

lemma at_both {k x q f l u m : ℕ}
    (l0 : 2 ≤ l) (lq : l ≤ q) (qu : q ≤ u) (hf : 8 ≤ f) (fm : f ≤ m)
    (h : ∀ t : ℕ, t ≤ x → t ≤
      k*(f+1)*(if t ≤ q then 1 else if t ≤ q^f then q^2 else q^f)) :
    Pays l u f (cutoff l u m k x) ((x-1)/k) := by
  have pq : 0 < q := by omega
  have pu : 0 < u := by omega
  have xp := h x le_rfl
  constructor
  · have far : 0 < (f+1)*u^f := by positivity
    by_cases zero : x=0
    · simpa only [zero,Nat.zero_sub,Nat.zero_div] using far
    have pk : 0 < k := by
      by_contra! hle
      rw [show k=0 by omega,zero_mul,zero_mul] at xp
      omega
    have g : x ≤ k*(f+1)*u^f := by
      apply xp.trans
      apply Nat.mul_le_mul_left
      split
      · exact Nat.one_le_pow _ _ pu
      split
      · exact (Nat.pow_le_pow_right pq (by omega : 2 ≤ f)).trans (Nat.pow_le_pow_left qu _)
      exact Nat.pow_le_pow_left qu _
    apply (Nat.div_lt_iff_lt_mul pk).mpr
    rw [mul_comm _ k,← mul_assoc]
    omega
  intro j hj lim jf
  unfold cutoff
  split
  · exact (Nat.pow_le_pow_right (by omega : 0<l) (by omega : j-2≤34)).trans
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  rename_i hbig
  have low : q^f < x := by
    by_contra! hle
    apply hbig
    apply xp.trans
    apply Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.succ_le_succ fm))
    split
    · exact Nat.one_le_pow _ _ pu
    exact Nat.pow_le_pow_left qu _
  have lt : q < q^f :=
    (pow_one q).symm.trans_lt (Nat.pow_lt_pow_right (by omega) (by omega))
  have side := h (q^f) low.le
  rw [if_neg lt.not_ge,if_pos le_rfl] at side
  have co : q^(f-2) ≤ k*(f+1) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < q^2 by positivity)
    rw [←pow_add,Nat.sub_add_cancel (by omega : 2 ≤ f)]
    exact side
  exact shorter l0 ((Nat.pow_le_pow_left lq _).trans co) j hj jf

lemma Pays.join {l u f a b c d : ℕ} (h : Pays l u f a b) (g : Pays l u f c d) :
    Pays l u f (min a c) (max b d) := by
  refine ⟨max_lt h.1 g.1,?_⟩
  intro j hj lim jf
  rcases le_total a c with t|t
  · rw [min_eq_left t]; exact h.2 j hj lim jf
  rw [min_eq_right t]
  exact g.2 j hj lim jf

end SevenSupport

/- More bounds on the last exponent in the fourth-power case. -/

/- The nontrivial cuts in f occur consecutively at 8,12,20,24,32,36. -/
namespace SevenSupport

def withinWindow (l u cap need : ℕ) : Bool :=
  if cap*9 < l^6 then false else
  if cap*13 < l^10 then decide (need < 9*u^8) else
  if cap*21 < l^18 then decide (need < 13*u^12) else
  if cap*25 < l^22 then decide (need < 21*u^20) else
  if cap*33 < l^30 then decide (need < 25*u^24) else
  if cap*37 < l^34 then decide (need < 33*u^32) else true

lemma withinWindow_ok {l u f cap need : ℕ} (p : 0 < u) (hf : 8 ≤ f)
    (mod : f%12=0 ∨ f%12=8) (v : Pays l u f cap need) :
    withinWindow l u cap need = true := by
  have large {j : ℕ} (lower : 8 ≤ j) (upper : j ≤ 36)
      (bad : cap*(j+1) < l^(j-2)) : f < j := by
    by_contra! e
    exact bad.not_ge (v.2 j lower upper e)
  have pay {j : ℕ} (le : f ≤ j) : need < (j+1)*u^j :=
    v.1.trans_le (Nat.mul_le_mul (Nat.succ_le_succ le) (Nat.pow_le_pow_right p le))
  unfold withinWindow
  split
  · rename_i h
    exact (h.not_ge (v.2 8 le_rfl (by decide) hf)).elim
  split
  · rename_i h
    have := large (j:=12) (by decide) (by decide) h
    exact decide_eq_true (pay (j:=8) (by omega))
  split
  · rename_i h
    have := large (j:=20) (by decide) (by decide) h
    exact decide_eq_true (pay (j:=12) (by omega))
  split
  · rename_i h
    have := large (j:=24) (by decide) (by decide) h
    exact decide_eq_true (pay (j:=20) (by omega))
  split
  · rename_i h
    have := large (j:=32) (by decide) (by decide) h
    exact decide_eq_true (pay (j:=24) (by omega))
  split
  · rename_i h
    have := large (j:=36) (by decide) (by decide) h
    exact decide_eq_true (pay (j:=32) (by omega))
  rfl

def checkJoint (l u m k : ℕ) (A B J I : Axis) : Bool :=
  let w (t : ℕ) := k*A.fee t*B.fee t*J.fee t*I.fee t
  let c (t : ℕ) := cutoff l u m (w t) t
  let d (t : ℕ) := (t-1)/w t
  let paid := min (min (c A.bottom) (c B.bottom)) (min (c J.bottom) (c I.bottom))
  let left := max (max (d A.bottom) (d B.bottom)) (max (d J.bottom) (d I.bottom))
  withinWindow l u paid left

end SevenSupport

/- More bounds on the last exponent in the fourth-power case. -/

/- The lower cost and upper size can be obtained from different powers. -/
namespace SevenSupport

def jointFee (A B J I : Axis) (t : ℕ) :=
  15*(A.high+1)*(B.high+1)*(J.high+1)*(I.high+1)*
    A.fee t*B.fee t*J.fee t*I.fee t

lemma allowJoint {r p q a b j i f l u m : ℕ} {A B J I : Axis}
    (h : Situation r p q a b j i f) (_qt : 320 ≤ q)
    (va : Placed A 3 a) (vb : Placed B 7 b) (vj : Placed J r j)
    (vi : Placed I p i) (fm : f ≤ m) (l0 : 2 ≤ l)
    (lq : l ≤ q) (qu : q ≤ u)
    (t : ℕ) (which : t ≤ 3^a ∨ t ≤ 7^b ∨ t ≤ r^j ∨ t ≤ p^i) :
    Pays l u f (cutoff l u m (jointFee A B J I t) t) ((t-1)/jointFee A B J I t) := by
  have hr := h.hr
  have hp := h.hp
  apply at_both l0 lq qu h.gf.1 fm
  intro v hv
  have up : v ≤ 3^a ∨ v ≤ 7^b ∨ v ≤ r^j ∨ v ≤ p^i ∨ v ≤ q^f := by
    rcases which with w|w|w|w
    · exact Or.inl (hv.trans w)
    · exact Or.inr (Or.inl (hv.trans w))
    · exact Or.inr (Or.inr (Or.inl (hv.trans w)))
    exact Or.inr (Or.inr (Or.inr (Or.inl (hv.trans w))))
  have d := Nat.mul_le_mul_left 15 (Nat.mul_le_mul (va.cost (by decide) h.ga.1 hv)
    (Nat.mul_le_mul (vb.cost (by decide) h.gb.1 hv)
    (Nat.mul_le_mul (vj.cost (by omega) h.gj.1 hv)
    (Nat.mul_le_mul (vi.cost (by omega) h.gi.1 hv) (fifth_fee (q:=q) (le_refl f) v)))))
  exact (h.thresh v up).trans (d.trans_eq (by unfold jointFee; ring))

def combined (A B J I : Axis) : Bool :=
  let c := A.small*B.small*J.small*I.small
  let d := A.large*B.large*J.large*I.large
  let x := A.m1*B.m1*J.m1*I.m1
  let y := A.g0*B.g0*J.g0*I.g0
  let top := 18*c*d
  let drop := top-(9*x*c+y*d)
  if drop=0 then true else
    checkJoint (low4 A B J I) (top/drop) (maximumF d)
      (15*(A.high+1)*(B.high+1)*(J.high+1)*(I.high+1)) A B J I

set_option maxHeartbeats 850000 in
lemma combined_ok {r p q a b j i f : ℕ} {A B J I : Axis}
    (h : Situation r p q a b j i f) (qt : 320 ≤ q)
    (va : Placed A 3 a) (vb : Placed B 7 b) (vj : Placed J r j)
    (vi : Placed I p i) : combined A B J I = true := by
  have hr : 3 ≤ r := (by decide : 3≤11).trans h.hr
  have hp : 3 ≤ p := (by decide : 3≤13).trans h.hp
  have hq : 3 ≤ q := by omega
  obtain ⟨_,_,a3,a4,a5,_⟩ := va.data (by decide) h.ga.1
  obtain ⟨_,_,b3,b4,b5,_⟩ := vb.data (by decide) h.gb.1
  obtain ⟨_,_,j3,j4,j5,_⟩ := vj.data hr h.gj.1
  obtain ⟨_,_,i3,i4,i5,_⟩ := vi.data hp h.gi.1
  have pp := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
    (scale_pos (by decide : 3 ≤ 3) a) (scale_pos (by decide : 3 ≤ 7) b))
      (scale_pos hr j)) (scale_pos hp i)
  obtain ⟨_,odd,lim,lt,ratio⟩ := ceiling h
  obtain ⟨_,_,_,l,_⟩ :=
    last_data hq (h.q0.odd_of_ne_two (by omega)) h.gf.1 odd lim lt h.eq
  have lq := (pay_ok h qt va vb vj vi).1
  have l0 : 2 ≤ low4 A B J I := (by decide : 2 ≤ 320).trans (le_max_left _ _)
  have bound := fit ratio (swap_mul (stack (stack (stack a3 b3) j3) i3))
    (swap_mul (stack (stack (stack a4 b4) j4) i4)) hq pp
  have v := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (va.mono (by decide)) (vb.mono (by decide))) (vj.mono hr)) (vi.mono hp)
  have fm := maxF_ok qt (last_limit h qt) l v
  unfold combined
  dsimp only
  split
  · rfl
  rename_i nz
  have qu := (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero nz)).mpr bound
  have allow := allowJoint h qt va vb vj vi fm l0 lq qu
  have cert := ((allow _ (Or.inl a5)).join (allow _ (Or.inr (Or.inl b5)))).join
    ((allow _ (Or.inr (Or.inr (Or.inl j5)))).join (allow _ (Or.inr (Or.inr (Or.inr i5)))))
  have residue := h.gf.2.2
  exact withinWindow_ok (lt_of_lt_of_le (by omega : 0 < q) qu) h.gf.1 (by omega) cert

def stronger (A B J I : Axis) := sharp4 A B J I && combined A B J I

def checkedBox (r p al au bl bu jl ju il iu : ℕ) : Bool :=
  scan4 stronger pin4 final4 pick4 90 ⟨3,al,au⟩ ⟨7,bl,bu⟩ ⟨r,jl,ju⟩ ⟨p,il,iu⟩

lemma proofBox {r p al au bl bu jl ju il iu : ℕ}
    (ok : checkedBox r p al au bl bu jl ju il iu=true) :
    Empty4 r p ⟨3,al,au⟩ ⟨7,bl,bu⟩ ⟨r,jl,ju⟩ ⟨p,il,iu⟩ := by
  intro q a b j i f h qt va vb vj vi
  exact descend4 stronger pin4 final4 pick4
    (fun w x y z => Bool.and_eq_true_iff.mpr ⟨sharp_ok h qt w x y z,combined_ok h qt w x y z⟩)
    (fun w x y z => fail_final h qt w x y z) va vb vj vi 90 ok

end SevenSupport

/- Fixed support checks. -/

namespace SevenSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_13_17 : clear5 11 13 17=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_13_19 : clear5 11 13 19=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_13_23 : clear5 11 13 23=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_13_29 : clear5 11 13 29=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_13_31 : clear5 11 13 31=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_13_37 : clear5 11 13 37=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_13_41 : clear5 11 13 41=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_13_43 : clear5 11 13 43=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_13_47 : clear5 11 13 47=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_13_53 : clear5 11 13 53=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_13_59 : clear5 11 13 59=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_13_61 : clear5 11 13 61=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_13_67 : clear5 11 13 67=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_13_71 : clear5 11 13 71=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_13_73 : clear5 11 13 73=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_13_79 : clear5 11 13 79=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_13_83 : clear5 11 13 83=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_13_89 : clear5 11 13 89=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_13_97 : clear5 11 13 97=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_13_101 : clear5 11 13 101=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_13_103 : clear5 11 13 103=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_13_107 : clear5 11 13 107=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_13_109 : clear5 11 13 109=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_13_113 : clear5 11 13 113=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_13_127 : clear5 11 13 127=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_13_131 : clear5 11 13 131=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_13_137 : clear5 11 13 137=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_13_139 : clear5 11 13 139=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_13_149 : clear5 11 13 149=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_13_151 : clear5 11 13 151=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_13_157 : clear5 11 13 157=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_13_163 : clear5 11 13 163=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_13_167 : clear5 11 13 167=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_13_173 : clear5 11 13 173=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_13_179 : clear5 11 13 179=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_13_181 : clear5 11 13 181=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_13_191 : clear5 11 13 191=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_13_193 : clear5 11 13 193=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_13_197 : clear5 11 13 197=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_13_199 : clear5 11 13 199=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_13_211 : clear5 11 13 211=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_13_223 : clear5 11 13 223=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_13_227 : clear5 11 13 227=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_13_229 : clear5 11 13 229=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_13_233 : clear5 11 13 233=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_13_239 : clear5 11 13 239=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_13_241 : clear5 11 13 241=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_13_251 : clear5 11 13 251=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_13_257 : clear5 11 13 257=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_13_263 : clear5 11 13 263=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_13_269 : clear5 11 13 269=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_13_271 : clear5 11 13 271=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_13_277 : clear5 11 13 277=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_13_281 : clear5 11 13 281=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_13_283 : clear5 11 13 283=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_13_293 : clear5 11 13 293=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_13_307 : clear5 11 13 307=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_13_311 : clear5 11 13 311=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_13_313 : clear5 11 13 313=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_13_317 : clear5 11 13 317=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_17_19 : clear5 11 17 19=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_17_23 : clear5 11 17 23=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_17_29 : clear5 11 17 29=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_17_31 : clear5 11 17 31=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_17_37 : clear5 11 17 37=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_17_41 : clear5 11 17 41=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_17_43 : clear5 11 17 43=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_17_47 : clear5 11 17 47=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_17_53 : clear5 11 17 53=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_17_59 : clear5 11 17 59=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_17_61 : clear5 11 17 61=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_17_67 : clear5 11 17 67=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_17_71 : clear5 11 17 71=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_17_73 : clear5 11 17 73=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_17_79 : clear5 11 17 79=true := by decide +kernel

end SevenSupport

/- Fixed support checks. -/

namespace SevenSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_17_83 : clear5 11 17 83=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_17_89 : clear5 11 17 89=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_17_97 : clear5 11 17 97=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_17_101 : clear5 11 17 101=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_17_103 : clear5 11 17 103=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_17_107 : clear5 11 17 107=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_17_109 : clear5 11 17 109=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_17_113 : clear5 11 17 113=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_17_127 : clear5 11 17 127=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_17_131 : clear5 11 17 131=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_17_137 : clear5 11 17 137=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_17_139 : clear5 11 17 139=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_17_149 : clear5 11 17 149=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_17_151 : clear5 11 17 151=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_17_157 : clear5 11 17 157=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_17_163 : clear5 11 17 163=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_17_167 : clear5 11 17 167=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_17_173 : clear5 11 17 173=true := by decide +kernel

end SevenSupport

/- Fixed support checks. -/

namespace SevenSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_17_179 : clear5 11 17 179=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_17_181 : clear5 11 17 181=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_17_191 : clear5 11 17 191=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_17_193 : clear5 11 17 193=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_17_197 : clear5 11 17 197=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_17_199 : clear5 11 17 199=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_17_211 : clear5 11 17 211=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_17_223 : clear5 11 17 223=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_17_227 : clear5 11 17 227=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_17_229 : clear5 11 17 229=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_17_233 : clear5 11 17 233=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_17_239 : clear5 11 17 239=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_17_241 : clear5 11 17 241=true := by decide +kernel

end SevenSupport

/- Fixed support checks. -/

namespace SevenSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_17_251 : clear5 11 17 251=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_17_257 : clear5 11 17 257=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_17_263 : clear5 11 17 263=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_17_269 : clear5 11 17 269=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_17_271 : clear5 11 17 271=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_17_277 : clear5 11 17 277=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_17_281 : clear5 11 17 281=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_17_283 : clear5 11 17 283=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_17_293 : clear5 11 17 293=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_17_307 : clear5 11 17 307=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_17_311 : clear5 11 17 311=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_17_313 : clear5 11 17 313=true := by decide +kernel

end SevenSupport

/- Fixed support checks. -/

namespace SevenSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_17_317 : clear5 11 17 317=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_19_23 : clear5 11 19 23=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_19_29 : clear5 11 19 29=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_19_31 : clear5 11 19 31=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_19_37 : clear5 11 19 37=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_19_41 : clear5 11 19 41=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_19_43 : clear5 11 19 43=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_19_47 : clear5 11 19 47=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_19_53 : clear5 11 19 53=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_19_59 : clear5 11 19 59=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_19_61 : clear5 11 19 61=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_19_67 : clear5 11 19 67=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_19_71 : clear5 11 19 71=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_19_73 : clear5 11 19 73=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_19_79 : clear5 11 19 79=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_19_83 : clear5 11 19 83=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_19_89 : clear5 11 19 89=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_19_97 : clear5 11 19 97=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_19_101 : clear5 11 19 101=true := by decide +kernel

end SevenSupport

/- Fixed support checks. -/

namespace SevenSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_19_103 : clear5 11 19 103=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_19_107 : clear5 11 19 107=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_19_109 : clear5 11 19 109=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_19_113 : clear5 11 19 113=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_19_127 : clear5 11 19 127=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_19_131 : clear5 11 19 131=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_19_137 : clear5 11 19 137=true := by decide +kernel

end SevenSupport

/- Fixed support checks. -/

namespace SevenSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_19_139 : clear5 11 19 139=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_19_149 : clear5 11 19 149=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_19_151 : clear5 11 19 151=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_19_157 : clear5 11 19 157=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_19_163 : clear5 11 19 163=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_19_167 : clear5 11 19 167=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_19_173 : clear5 11 19 173=true := by decide +kernel

end SevenSupport

/- Fixed support checks. -/

namespace SevenSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_19_179 : clear5 11 19 179=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_19_181 : clear5 11 19 181=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_19_191 : clear5 11 19 191=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_19_193 : clear5 11 19 193=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_19_197 : clear5 11 19 197=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_19_199 : clear5 11 19 199=true := by decide +kernel

end SevenSupport

/- Fixed support checks. -/

namespace SevenSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_19_211 : clear5 11 19 211=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_19_223 : clear5 11 19 223=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_19_227 : clear5 11 19 227=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_19_229 : clear5 11 19 229=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_19_233 : clear5 11 19 233=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_19_239 : clear5 11 19 239=true := by decide +kernel

end SevenSupport

/- Fixed support checks. -/

namespace SevenSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_19_241 : clear5 11 19 241=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_19_251 : clear5 11 19 251=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_19_257 : clear5 11 19 257=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_19_263 : clear5 11 19 263=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_19_269 : clear5 11 19 269=true := by decide +kernel

end SevenSupport

/- Fixed support checks. -/

namespace SevenSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_19_271 : clear5 11 19 271=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_19_277 : clear5 11 19 277=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_19_281 : clear5 11 19 281=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_19_283 : clear5 11 19 283=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_19_293 : clear5 11 19 293=true := by decide +kernel

end SevenSupport

/- Fixed support checks. -/

namespace SevenSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_19_307 : clear5 11 19 307=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_19_311 : clear5 11 19 311=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_19_313 : clear5 11 19 313=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_19_317 : clear5 11 19 317=true := by decide +kernel

end SevenSupport

/- Verification for each prime in the stated intervals. -/

namespace SevenSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 3500 in
lemma good11_13 {q : ℕ} (gt : 13<q) (pr : q.Prime) (lt : q<320) :
    clear5 11 13 q=true := by
  have t : ∀ i : Fin 320, 13 < i.val → i.val.Prime → i.val ∈ [17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317] := by decide +kernel
  have g : q ∈ [17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317] := t ⟨q,lt⟩ gt pr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at g
  rcases g with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ok11_13_17
  · exact ok11_13_19
  · exact ok11_13_23
  · exact ok11_13_29
  · exact ok11_13_31
  · exact ok11_13_37
  · exact ok11_13_41
  · exact ok11_13_43
  · exact ok11_13_47
  · exact ok11_13_53
  · exact ok11_13_59
  · exact ok11_13_61
  · exact ok11_13_67
  · exact ok11_13_71
  · exact ok11_13_73
  · exact ok11_13_79
  · exact ok11_13_83
  · exact ok11_13_89
  · exact ok11_13_97
  · exact ok11_13_101
  · exact ok11_13_103
  · exact ok11_13_107
  · exact ok11_13_109
  · exact ok11_13_113
  · exact ok11_13_127
  · exact ok11_13_131
  · exact ok11_13_137
  · exact ok11_13_139
  · exact ok11_13_149
  · exact ok11_13_151
  · exact ok11_13_157
  · exact ok11_13_163
  · exact ok11_13_167
  · exact ok11_13_173
  · exact ok11_13_179
  · exact ok11_13_181
  · exact ok11_13_191
  · exact ok11_13_193
  · exact ok11_13_197
  · exact ok11_13_199
  · exact ok11_13_211
  · exact ok11_13_223
  · exact ok11_13_227
  · exact ok11_13_229
  · exact ok11_13_233
  · exact ok11_13_239
  · exact ok11_13_241
  · exact ok11_13_251
  · exact ok11_13_257
  · exact ok11_13_263
  · exact ok11_13_269
  · exact ok11_13_271
  · exact ok11_13_277
  · exact ok11_13_281
  · exact ok11_13_283
  · exact ok11_13_293
  · exact ok11_13_307
  · exact ok11_13_311
  · exact ok11_13_313
  · exact ok11_13_317

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 3500 in
lemma good11_17 {q : ℕ} (gt : 17<q) (pr : q.Prime) (lt : q<320) :
    clear5 11 17 q=true := by
  have t : ∀ i : Fin 320, 17 < i.val → i.val.Prime → i.val ∈ [19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317] := by decide +kernel
  have g : q ∈ [19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317] := t ⟨q,lt⟩ gt pr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at g
  rcases g with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ok11_17_19
  · exact ok11_17_23
  · exact ok11_17_29
  · exact ok11_17_31
  · exact ok11_17_37
  · exact ok11_17_41
  · exact ok11_17_43
  · exact ok11_17_47
  · exact ok11_17_53
  · exact ok11_17_59
  · exact ok11_17_61
  · exact ok11_17_67
  · exact ok11_17_71
  · exact ok11_17_73
  · exact ok11_17_79
  · exact ok11_17_83
  · exact ok11_17_89
  · exact ok11_17_97
  · exact ok11_17_101
  · exact ok11_17_103
  · exact ok11_17_107
  · exact ok11_17_109
  · exact ok11_17_113
  · exact ok11_17_127
  · exact ok11_17_131
  · exact ok11_17_137
  · exact ok11_17_139
  · exact ok11_17_149
  · exact ok11_17_151
  · exact ok11_17_157
  · exact ok11_17_163
  · exact ok11_17_167
  · exact ok11_17_173
  · exact ok11_17_179
  · exact ok11_17_181
  · exact ok11_17_191
  · exact ok11_17_193
  · exact ok11_17_197
  · exact ok11_17_199
  · exact ok11_17_211
  · exact ok11_17_223
  · exact ok11_17_227
  · exact ok11_17_229
  · exact ok11_17_233
  · exact ok11_17_239
  · exact ok11_17_241
  · exact ok11_17_251
  · exact ok11_17_257
  · exact ok11_17_263
  · exact ok11_17_269
  · exact ok11_17_271
  · exact ok11_17_277
  · exact ok11_17_281
  · exact ok11_17_283
  · exact ok11_17_293
  · exact ok11_17_307
  · exact ok11_17_311
  · exact ok11_17_313
  · exact ok11_17_317

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 3500 in
lemma good11_19 {q : ℕ} (gt : 19<q) (pr : q.Prime) (lt : q<320) :
    clear5 11 19 q=true := by
  have t : ∀ i : Fin 320, 19 < i.val → i.val.Prime → i.val ∈ [23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317] := by decide +kernel
  have g : q ∈ [23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317] := t ⟨q,lt⟩ gt pr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at g
  rcases g with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ok11_19_23
  · exact ok11_19_29
  · exact ok11_19_31
  · exact ok11_19_37
  · exact ok11_19_41
  · exact ok11_19_43
  · exact ok11_19_47
  · exact ok11_19_53
  · exact ok11_19_59
  · exact ok11_19_61
  · exact ok11_19_67
  · exact ok11_19_71
  · exact ok11_19_73
  · exact ok11_19_79
  · exact ok11_19_83
  · exact ok11_19_89
  · exact ok11_19_97
  · exact ok11_19_101
  · exact ok11_19_103
  · exact ok11_19_107
  · exact ok11_19_109
  · exact ok11_19_113
  · exact ok11_19_127
  · exact ok11_19_131
  · exact ok11_19_137
  · exact ok11_19_139
  · exact ok11_19_149
  · exact ok11_19_151
  · exact ok11_19_157
  · exact ok11_19_163
  · exact ok11_19_167
  · exact ok11_19_173
  · exact ok11_19_179
  · exact ok11_19_181
  · exact ok11_19_191
  · exact ok11_19_193
  · exact ok11_19_197
  · exact ok11_19_199
  · exact ok11_19_211
  · exact ok11_19_223
  · exact ok11_19_227
  · exact ok11_19_229
  · exact ok11_19_233
  · exact ok11_19_239
  · exact ok11_19_241
  · exact ok11_19_251
  · exact ok11_19_257
  · exact ok11_19_263
  · exact ok11_19_269
  · exact ok11_19_271
  · exact ok11_19_277
  · exact ok11_19_281
  · exact ok11_19_283
  · exact ok11_19_293
  · exact ok11_19_307
  · exact ok11_19_311
  · exact ok11_19_313
  · exact ok11_19_317

end SevenSupport

namespace SevenSupport

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_13_1 : checkedBox 11 13 0 1050 0 199 0 323 0 323 = true := by decide +kernel

theorem bound11_13 {q a b j i f : ℕ} (h : Situation 11 13 q a b j i f)
    (qt : 320 ≤ q) : False := by
  obtain ⟨va,vb,vj,vi⟩ := full_axes h
  exact (proofBox box11_13_1) h qt va vb vj vi

end SevenSupport

/- Joined threshold tests. -/

namespace SevenSupport

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_17_1 : checkedBox 11 17 0 0 0 199 0 323 0 323 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_17_2 : checkedBox 11 17 1 2 0 199 0 323 0 323 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_17_3 : checkedBox 11 17 3 6 0 0 0 323 0 323 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_17_4 : checkedBox 11 17 3 6 1 199 0 0 0 323 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_17_5 : checkedBox 11 17 3 4 1 199 1 2 0 323 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_17_6 : checkedBox 11 17 3 4 1 199 3 323 0 0 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_17_7 : checkedBox 11 17 3 4 1 2 3 323 1 323 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_17_8 : checkedBox 11 17 3 4 3 199 3 323 1 2 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_17_9 : checkedBox 11 17 3 4 3 199 3 6 3 323 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_17_10 : checkedBox 11 17 3 3 3 199 7 323 3 323 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_17_11 : checkedBox 11 17 4 4 3 6 7 323 3 323 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_17_12 : checkedBox 11 17 4 4 7 199 7 323 3 6 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_17_13 : checkedBox 11 17 4 4 7 199 7 323 7 323 = true := by decide +kernel

lemma box11_17_14 : Empty4 11 17 ⟨3,4,4⟩ ⟨7,7,199⟩ ⟨11,7,323⟩ ⟨17,3,323⟩ :=
  joinI (proofBox box11_17_12) (proofBox box11_17_13)

lemma box11_17_15 : Empty4 11 17 ⟨3,4,4⟩ ⟨7,3,199⟩ ⟨11,7,323⟩ ⟨17,3,323⟩ :=
  joinB (proofBox box11_17_11) box11_17_14

lemma box11_17_16 : Empty4 11 17 ⟨3,3,4⟩ ⟨7,3,199⟩ ⟨11,7,323⟩ ⟨17,3,323⟩ :=
  joinA (proofBox box11_17_10) box11_17_15

lemma box11_17_17 : Empty4 11 17 ⟨3,3,4⟩ ⟨7,3,199⟩ ⟨11,3,323⟩ ⟨17,3,323⟩ :=
  joinJ (proofBox box11_17_9) box11_17_16

lemma box11_17_18 : Empty4 11 17 ⟨3,3,4⟩ ⟨7,3,199⟩ ⟨11,3,323⟩ ⟨17,1,323⟩ :=
  joinI (proofBox box11_17_8) box11_17_17

lemma box11_17_19 : Empty4 11 17 ⟨3,3,4⟩ ⟨7,1,199⟩ ⟨11,3,323⟩ ⟨17,1,323⟩ :=
  joinB (proofBox box11_17_7) box11_17_18

lemma box11_17_20 : Empty4 11 17 ⟨3,3,4⟩ ⟨7,1,199⟩ ⟨11,3,323⟩ ⟨17,0,323⟩ :=
  joinI (proofBox box11_17_6) box11_17_19

lemma box11_17_21 : Empty4 11 17 ⟨3,3,4⟩ ⟨7,1,199⟩ ⟨11,1,323⟩ ⟨17,0,323⟩ :=
  joinJ (proofBox box11_17_5) box11_17_20

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_17_22 : checkedBox 11 17 5 6 1 199 1 2 0 323 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_17_23 : checkedBox 11 17 5 6 1 199 3 323 0 0 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_17_24 : checkedBox 11 17 5 6 1 2 3 323 1 323 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_17_25 : checkedBox 11 17 5 6 3 199 3 323 1 2 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_17_26 : checkedBox 11 17 5 6 3 199 3 6 3 323 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_17_27 : checkedBox 11 17 5 6 3 199 7 323 3 323 = true := by decide +kernel

lemma box11_17_28 : Empty4 11 17 ⟨3,5,6⟩ ⟨7,3,199⟩ ⟨11,3,323⟩ ⟨17,3,323⟩ :=
  joinJ (proofBox box11_17_26) (proofBox box11_17_27)

lemma box11_17_29 : Empty4 11 17 ⟨3,5,6⟩ ⟨7,3,199⟩ ⟨11,3,323⟩ ⟨17,1,323⟩ :=
  joinI (proofBox box11_17_25) box11_17_28

lemma box11_17_30 : Empty4 11 17 ⟨3,5,6⟩ ⟨7,1,199⟩ ⟨11,3,323⟩ ⟨17,1,323⟩ :=
  joinB (proofBox box11_17_24) box11_17_29

lemma box11_17_31 : Empty4 11 17 ⟨3,5,6⟩ ⟨7,1,199⟩ ⟨11,3,323⟩ ⟨17,0,323⟩ :=
  joinI (proofBox box11_17_23) box11_17_30

lemma box11_17_32 : Empty4 11 17 ⟨3,5,6⟩ ⟨7,1,199⟩ ⟨11,1,323⟩ ⟨17,0,323⟩ :=
  joinJ (proofBox box11_17_22) box11_17_31

lemma box11_17_33 : Empty4 11 17 ⟨3,3,6⟩ ⟨7,1,199⟩ ⟨11,1,323⟩ ⟨17,0,323⟩ :=
  joinA box11_17_21 box11_17_32

lemma box11_17_34 : Empty4 11 17 ⟨3,3,6⟩ ⟨7,1,199⟩ ⟨11,0,323⟩ ⟨17,0,323⟩ :=
  joinJ (proofBox box11_17_4) box11_17_33

lemma box11_17_35 : Empty4 11 17 ⟨3,3,6⟩ ⟨7,0,199⟩ ⟨11,0,323⟩ ⟨17,0,323⟩ :=
  joinB (proofBox box11_17_3) box11_17_34

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_17_36 : checkedBox 11 17 7 14 0 0 0 0 0 323 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_17_37 : checkedBox 11 17 7 14 0 0 1 2 0 323 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_17_38 : checkedBox 11 17 7 14 0 0 3 323 0 0 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_17_39 : checkedBox 11 17 7 9 0 0 3 323 1 323 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_17_40 : checkedBox 11 17 10 14 0 0 3 323 1 2 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_17_41 : checkedBox 11 17 10 14 0 0 3 6 3 323 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_17_42 : checkedBox 11 17 10 11 0 0 7 323 3 323 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_17_43 : checkedBox 11 17 12 14 0 0 7 323 3 323 = true := by decide +kernel

lemma box11_17_44 : Empty4 11 17 ⟨3,10,14⟩ ⟨7,0,0⟩ ⟨11,7,323⟩ ⟨17,3,323⟩ :=
  joinA (proofBox box11_17_42) (proofBox box11_17_43)

lemma box11_17_45 : Empty4 11 17 ⟨3,10,14⟩ ⟨7,0,0⟩ ⟨11,3,323⟩ ⟨17,3,323⟩ :=
  joinJ (proofBox box11_17_41) box11_17_44

lemma box11_17_46 : Empty4 11 17 ⟨3,10,14⟩ ⟨7,0,0⟩ ⟨11,3,323⟩ ⟨17,1,323⟩ :=
  joinI (proofBox box11_17_40) box11_17_45

lemma box11_17_47 : Empty4 11 17 ⟨3,7,14⟩ ⟨7,0,0⟩ ⟨11,3,323⟩ ⟨17,1,323⟩ :=
  joinA (proofBox box11_17_39) box11_17_46

lemma box11_17_48 : Empty4 11 17 ⟨3,7,14⟩ ⟨7,0,0⟩ ⟨11,3,323⟩ ⟨17,0,323⟩ :=
  joinI (proofBox box11_17_38) box11_17_47

lemma box11_17_49 : Empty4 11 17 ⟨3,7,14⟩ ⟨7,0,0⟩ ⟨11,1,323⟩ ⟨17,0,323⟩ :=
  joinJ (proofBox box11_17_37) box11_17_48

lemma box11_17_50 : Empty4 11 17 ⟨3,7,14⟩ ⟨7,0,0⟩ ⟨11,0,323⟩ ⟨17,0,323⟩ :=
  joinJ (proofBox box11_17_36) box11_17_49

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_17_51 : checkedBox 11 17 7 14 1 199 0 0 0 323 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_17_52 : checkedBox 11 17 7 14 1 199 1 2 0 323 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_17_53 : checkedBox 11 17 7 14 1 199 3 323 0 0 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_17_54 : checkedBox 11 17 7 14 1 199 3 323 1 323 = true := by decide +kernel

lemma box11_17_55 : Empty4 11 17 ⟨3,7,14⟩ ⟨7,1,199⟩ ⟨11,3,323⟩ ⟨17,0,323⟩ :=
  joinI (proofBox box11_17_53) (proofBox box11_17_54)

lemma box11_17_56 : Empty4 11 17 ⟨3,7,14⟩ ⟨7,1,199⟩ ⟨11,1,323⟩ ⟨17,0,323⟩ :=
  joinJ (proofBox box11_17_52) box11_17_55

lemma box11_17_57 : Empty4 11 17 ⟨3,7,14⟩ ⟨7,1,199⟩ ⟨11,0,323⟩ ⟨17,0,323⟩ :=
  joinJ (proofBox box11_17_51) box11_17_56

lemma box11_17_58 : Empty4 11 17 ⟨3,7,14⟩ ⟨7,0,199⟩ ⟨11,0,323⟩ ⟨17,0,323⟩ :=
  joinB box11_17_50 box11_17_57

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_17_59 : checkedBox 11 17 15 1050 0 0 0 0 0 323 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_17_60 : checkedBox 11 17 15 1050 0 0 1 2 0 323 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_17_61 : checkedBox 11 17 15 30 0 0 3 323 0 0 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_17_62 : checkedBox 11 17 15 30 0 0 3 323 1 2 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_17_63 : checkedBox 11 17 15 30 0 0 3 323 3 323 = true := by decide +kernel

lemma box11_17_64 : Empty4 11 17 ⟨3,15,30⟩ ⟨7,0,0⟩ ⟨11,3,323⟩ ⟨17,1,323⟩ :=
  joinI (proofBox box11_17_62) (proofBox box11_17_63)

lemma box11_17_65 : Empty4 11 17 ⟨3,15,30⟩ ⟨7,0,0⟩ ⟨11,3,323⟩ ⟨17,0,323⟩ :=
  joinI (proofBox box11_17_61) box11_17_64

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_17_66 : checkedBox 11 17 31 1050 0 0 3 323 0 323 = true := by decide +kernel

lemma box11_17_67 : Empty4 11 17 ⟨3,15,1050⟩ ⟨7,0,0⟩ ⟨11,3,323⟩ ⟨17,0,323⟩ :=
  joinA box11_17_65 (proofBox box11_17_66)

lemma box11_17_68 : Empty4 11 17 ⟨3,15,1050⟩ ⟨7,0,0⟩ ⟨11,1,323⟩ ⟨17,0,323⟩ :=
  joinJ (proofBox box11_17_60) box11_17_67

lemma box11_17_69 : Empty4 11 17 ⟨3,15,1050⟩ ⟨7,0,0⟩ ⟨11,0,323⟩ ⟨17,0,323⟩ :=
  joinJ (proofBox box11_17_59) box11_17_68

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_17_70 : checkedBox 11 17 15 1050 1 199 0 0 0 323 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_17_71 : checkedBox 11 17 15 1050 1 199 1 323 0 323 = true := by decide +kernel

lemma box11_17_72 : Empty4 11 17 ⟨3,15,1050⟩ ⟨7,1,199⟩ ⟨11,0,323⟩ ⟨17,0,323⟩ :=
  joinJ (proofBox box11_17_70) (proofBox box11_17_71)

lemma box11_17_73 : Empty4 11 17 ⟨3,15,1050⟩ ⟨7,0,199⟩ ⟨11,0,323⟩ ⟨17,0,323⟩ :=
  joinB box11_17_69 box11_17_72

lemma box11_17_74 : Empty4 11 17 ⟨3,7,1050⟩ ⟨7,0,199⟩ ⟨11,0,323⟩ ⟨17,0,323⟩ :=
  joinA box11_17_58 box11_17_73

lemma box11_17_75 : Empty4 11 17 ⟨3,3,1050⟩ ⟨7,0,199⟩ ⟨11,0,323⟩ ⟨17,0,323⟩ :=
  joinA box11_17_35 box11_17_74

lemma box11_17_76 : Empty4 11 17 ⟨3,1,1050⟩ ⟨7,0,199⟩ ⟨11,0,323⟩ ⟨17,0,323⟩ :=
  joinA (proofBox box11_17_2) box11_17_75

lemma box11_17_77 : Empty4 11 17 ⟨3,0,1050⟩ ⟨7,0,199⟩ ⟨11,0,323⟩ ⟨17,0,323⟩ :=
  joinA (proofBox box11_17_1) box11_17_76

theorem bound11_17 {q a b j i f : ℕ} (h : Situation 11 17 q a b j i f)
    (qt : 320 ≤ q) : False := by
  obtain ⟨va,vb,vj,vi⟩ := full_axes h
  exact box11_17_77 h qt va vb vj vi

end SevenSupport

/- Joined threshold tests. -/

namespace SevenSupport

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_19_1 : checkedBox 11 19 0 0 0 199 0 323 0 323 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_19_2 : checkedBox 11 19 1 2 0 199 0 323 0 323 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_19_3 : checkedBox 11 19 3 6 0 199 0 323 0 323 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_19_4 : checkedBox 11 19 7 14 0 0 0 323 0 323 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_19_5 : checkedBox 11 19 7 14 1 199 0 0 0 323 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_19_6 : checkedBox 11 19 7 14 1 2 1 2 0 323 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_19_7 : checkedBox 11 19 7 14 3 199 1 2 0 0 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_19_8 : checkedBox 11 19 7 9 3 199 1 2 1 323 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_19_9 : checkedBox 11 19 10 14 3 199 1 2 1 2 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_19_10 : checkedBox 11 19 10 14 3 6 1 2 3 323 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_19_11 : checkedBox 11 19 10 14 7 199 1 2 3 323 = true := by decide +kernel

lemma box11_19_12 : Empty4 11 19 ⟨3,10,14⟩ ⟨7,3,199⟩ ⟨11,1,2⟩ ⟨19,3,323⟩ :=
  joinB (proofBox box11_19_10) (proofBox box11_19_11)

lemma box11_19_13 : Empty4 11 19 ⟨3,10,14⟩ ⟨7,3,199⟩ ⟨11,1,2⟩ ⟨19,1,323⟩ :=
  joinI (proofBox box11_19_9) box11_19_12

lemma box11_19_14 : Empty4 11 19 ⟨3,7,14⟩ ⟨7,3,199⟩ ⟨11,1,2⟩ ⟨19,1,323⟩ :=
  joinA (proofBox box11_19_8) box11_19_13

lemma box11_19_15 : Empty4 11 19 ⟨3,7,14⟩ ⟨7,3,199⟩ ⟨11,1,2⟩ ⟨19,0,323⟩ :=
  joinI (proofBox box11_19_7) box11_19_14

lemma box11_19_16 : Empty4 11 19 ⟨3,7,14⟩ ⟨7,1,199⟩ ⟨11,1,2⟩ ⟨19,0,323⟩ :=
  joinB (proofBox box11_19_6) box11_19_15

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_19_17 : checkedBox 11 19 7 14 1 2 3 323 0 0 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_19_18 : checkedBox 11 19 7 9 1 2 3 323 1 2 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_19_19 : checkedBox 11 19 7 9 1 2 3 6 3 323 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_19_20 : checkedBox 11 19 7 7 1 2 7 323 3 323 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_19_21 : checkedBox 11 19 8 9 1 2 7 323 3 6 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_19_22 : checkedBox 11 19 8 9 1 2 7 323 7 323 = true := by decide +kernel

lemma box11_19_23 : Empty4 11 19 ⟨3,8,9⟩ ⟨7,1,2⟩ ⟨11,7,323⟩ ⟨19,3,323⟩ :=
  joinI (proofBox box11_19_21) (proofBox box11_19_22)

lemma box11_19_24 : Empty4 11 19 ⟨3,7,9⟩ ⟨7,1,2⟩ ⟨11,7,323⟩ ⟨19,3,323⟩ :=
  joinA (proofBox box11_19_20) box11_19_23

lemma box11_19_25 : Empty4 11 19 ⟨3,7,9⟩ ⟨7,1,2⟩ ⟨11,3,323⟩ ⟨19,3,323⟩ :=
  joinJ (proofBox box11_19_19) box11_19_24

lemma box11_19_26 : Empty4 11 19 ⟨3,7,9⟩ ⟨7,1,2⟩ ⟨11,3,323⟩ ⟨19,1,323⟩ :=
  joinI (proofBox box11_19_18) box11_19_25

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_19_27 : checkedBox 11 19 10 14 1 2 3 323 1 2 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_19_28 : checkedBox 11 19 10 14 1 2 3 6 3 323 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_19_29 : checkedBox 11 19 10 11 1 2 7 323 3 6 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_19_30 : checkedBox 11 19 10 11 1 1 7 323 7 323 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_19_31 : checkedBox 11 19 10 11 2 2 7 323 7 323 = true := by decide +kernel

lemma box11_19_32 : Empty4 11 19 ⟨3,10,11⟩ ⟨7,1,2⟩ ⟨11,7,323⟩ ⟨19,7,323⟩ :=
  joinB (proofBox box11_19_30) (proofBox box11_19_31)

lemma box11_19_33 : Empty4 11 19 ⟨3,10,11⟩ ⟨7,1,2⟩ ⟨11,7,323⟩ ⟨19,3,323⟩ :=
  joinI (proofBox box11_19_29) box11_19_32

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_19_34 : checkedBox 11 19 12 14 1 2 7 323 3 6 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_19_35 : checkedBox 11 19 12 14 1 1 7 14 7 323 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_19_36 : checkedBox 11 19 12 14 1 1 15 323 7 323 = true := by decide +kernel

lemma box11_19_37 : Empty4 11 19 ⟨3,12,14⟩ ⟨7,1,1⟩ ⟨11,7,323⟩ ⟨19,7,323⟩ :=
  joinJ (proofBox box11_19_35) (proofBox box11_19_36)

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_19_38 : checkedBox 11 19 12 14 2 2 7 323 7 323 = true := by decide +kernel

lemma box11_19_39 : Empty4 11 19 ⟨3,12,14⟩ ⟨7,1,2⟩ ⟨11,7,323⟩ ⟨19,7,323⟩ :=
  joinB box11_19_37 (proofBox box11_19_38)

lemma box11_19_40 : Empty4 11 19 ⟨3,12,14⟩ ⟨7,1,2⟩ ⟨11,7,323⟩ ⟨19,3,323⟩ :=
  joinI (proofBox box11_19_34) box11_19_39

lemma box11_19_41 : Empty4 11 19 ⟨3,10,14⟩ ⟨7,1,2⟩ ⟨11,7,323⟩ ⟨19,3,323⟩ :=
  joinA box11_19_33 box11_19_40

lemma box11_19_42 : Empty4 11 19 ⟨3,10,14⟩ ⟨7,1,2⟩ ⟨11,3,323⟩ ⟨19,3,323⟩ :=
  joinJ (proofBox box11_19_28) box11_19_41

lemma box11_19_43 : Empty4 11 19 ⟨3,10,14⟩ ⟨7,1,2⟩ ⟨11,3,323⟩ ⟨19,1,323⟩ :=
  joinI (proofBox box11_19_27) box11_19_42

lemma box11_19_44 : Empty4 11 19 ⟨3,7,14⟩ ⟨7,1,2⟩ ⟨11,3,323⟩ ⟨19,1,323⟩ :=
  joinA box11_19_26 box11_19_43

lemma box11_19_45 : Empty4 11 19 ⟨3,7,14⟩ ⟨7,1,2⟩ ⟨11,3,323⟩ ⟨19,0,323⟩ :=
  joinI (proofBox box11_19_17) box11_19_44

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_19_46 : checkedBox 11 19 7 14 3 199 3 323 0 0 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_19_47 : checkedBox 11 19 7 9 3 199 3 6 1 2 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_19_48 : checkedBox 11 19 7 9 3 199 7 323 1 2 = true := by decide +kernel

lemma box11_19_49 : Empty4 11 19 ⟨3,7,9⟩ ⟨7,3,199⟩ ⟨11,3,323⟩ ⟨19,1,2⟩ :=
  joinJ (proofBox box11_19_47) (proofBox box11_19_48)

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_19_50 : checkedBox 11 19 7 9 3 6 3 6 3 323 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_19_51 : checkedBox 11 19 7 7 7 199 3 6 3 323 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_19_52 : checkedBox 11 19 8 9 7 199 3 6 3 6 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_19_53 : checkedBox 11 19 8 9 7 199 3 4 7 323 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_19_54 : checkedBox 11 19 8 9 7 199 5 6 7 323 = true := by decide +kernel

lemma box11_19_55 : Empty4 11 19 ⟨3,8,9⟩ ⟨7,7,199⟩ ⟨11,3,6⟩ ⟨19,7,323⟩ :=
  joinJ (proofBox box11_19_53) (proofBox box11_19_54)

lemma box11_19_56 : Empty4 11 19 ⟨3,8,9⟩ ⟨7,7,199⟩ ⟨11,3,6⟩ ⟨19,3,323⟩ :=
  joinI (proofBox box11_19_52) box11_19_55

lemma box11_19_57 : Empty4 11 19 ⟨3,7,9⟩ ⟨7,7,199⟩ ⟨11,3,6⟩ ⟨19,3,323⟩ :=
  joinA (proofBox box11_19_51) box11_19_56

lemma box11_19_58 : Empty4 11 19 ⟨3,7,9⟩ ⟨7,3,199⟩ ⟨11,3,6⟩ ⟨19,3,323⟩ :=
  joinB (proofBox box11_19_50) box11_19_57

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_19_59 : checkedBox 11 19 7 7 3 6 7 323 3 323 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_19_60 : checkedBox 11 19 8 9 3 6 7 323 3 6 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_19_61 : checkedBox 11 19 8 9 3 6 7 14 7 323 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_19_62 : checkedBox 11 19 8 9 3 4 15 323 7 323 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_19_63 : checkedBox 11 19 8 9 5 6 15 323 7 323 = true := by decide +kernel

lemma box11_19_64 : Empty4 11 19 ⟨3,8,9⟩ ⟨7,3,6⟩ ⟨11,15,323⟩ ⟨19,7,323⟩ :=
  joinB (proofBox box11_19_62) (proofBox box11_19_63)

lemma box11_19_65 : Empty4 11 19 ⟨3,8,9⟩ ⟨7,3,6⟩ ⟨11,7,323⟩ ⟨19,7,323⟩ :=
  joinJ (proofBox box11_19_61) box11_19_64

lemma box11_19_66 : Empty4 11 19 ⟨3,8,9⟩ ⟨7,3,6⟩ ⟨11,7,323⟩ ⟨19,3,323⟩ :=
  joinI (proofBox box11_19_60) box11_19_65

lemma box11_19_67 : Empty4 11 19 ⟨3,7,9⟩ ⟨7,3,6⟩ ⟨11,7,323⟩ ⟨19,3,323⟩ :=
  joinA (proofBox box11_19_59) box11_19_66

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_19_68 : checkedBox 11 19 7 7 7 199 7 323 3 6 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_19_69 : checkedBox 11 19 7 7 7 14 7 14 7 323 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_19_70 : checkedBox 11 19 7 7 15 199 7 14 7 323 = true := by decide +kernel

lemma box11_19_71 : Empty4 11 19 ⟨3,7,7⟩ ⟨7,7,199⟩ ⟨11,7,14⟩ ⟨19,7,323⟩ :=
  joinB (proofBox box11_19_69) (proofBox box11_19_70)

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_19_72 : checkedBox 11 19 7 7 7 199 15 323 7 323 = true := by decide +kernel

lemma box11_19_73 : Empty4 11 19 ⟨3,7,7⟩ ⟨7,7,199⟩ ⟨11,7,323⟩ ⟨19,7,323⟩ :=
  joinJ box11_19_71 (proofBox box11_19_72)

lemma box11_19_74 : Empty4 11 19 ⟨3,7,7⟩ ⟨7,7,199⟩ ⟨11,7,323⟩ ⟨19,3,323⟩ :=
  joinI (proofBox box11_19_68) box11_19_73

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_19_75 : checkedBox 11 19 8 9 7 199 7 323 3 6 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_19_76 : checkedBox 11 19 8 9 7 199 7 323 7 323 = true := by decide +kernel

lemma box11_19_77 : Empty4 11 19 ⟨3,8,9⟩ ⟨7,7,199⟩ ⟨11,7,323⟩ ⟨19,3,323⟩ :=
  joinI (proofBox box11_19_75) (proofBox box11_19_76)

lemma box11_19_78 : Empty4 11 19 ⟨3,7,9⟩ ⟨7,7,199⟩ ⟨11,7,323⟩ ⟨19,3,323⟩ :=
  joinA box11_19_74 box11_19_77

lemma box11_19_79 : Empty4 11 19 ⟨3,7,9⟩ ⟨7,3,199⟩ ⟨11,7,323⟩ ⟨19,3,323⟩ :=
  joinB box11_19_67 box11_19_78

lemma box11_19_80 : Empty4 11 19 ⟨3,7,9⟩ ⟨7,3,199⟩ ⟨11,3,323⟩ ⟨19,3,323⟩ :=
  joinJ box11_19_58 box11_19_79

lemma box11_19_81 : Empty4 11 19 ⟨3,7,9⟩ ⟨7,3,199⟩ ⟨11,3,323⟩ ⟨19,1,323⟩ :=
  joinI box11_19_49 box11_19_80

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_19_82 : checkedBox 11 19 10 14 3 199 3 6 1 2 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_19_83 : checkedBox 11 19 10 14 3 199 7 323 1 2 = true := by decide +kernel

lemma box11_19_84 : Empty4 11 19 ⟨3,10,14⟩ ⟨7,3,199⟩ ⟨11,3,323⟩ ⟨19,1,2⟩ :=
  joinJ (proofBox box11_19_82) (proofBox box11_19_83)

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_19_85 : checkedBox 11 19 10 14 3 199 3 323 3 323 = true := by decide +kernel

lemma box11_19_86 : Empty4 11 19 ⟨3,10,14⟩ ⟨7,3,199⟩ ⟨11,3,323⟩ ⟨19,1,323⟩ :=
  joinI box11_19_84 (proofBox box11_19_85)

lemma box11_19_87 : Empty4 11 19 ⟨3,7,14⟩ ⟨7,3,199⟩ ⟨11,3,323⟩ ⟨19,1,323⟩ :=
  joinA box11_19_81 box11_19_86

lemma box11_19_88 : Empty4 11 19 ⟨3,7,14⟩ ⟨7,3,199⟩ ⟨11,3,323⟩ ⟨19,0,323⟩ :=
  joinI (proofBox box11_19_46) box11_19_87

lemma box11_19_89 : Empty4 11 19 ⟨3,7,14⟩ ⟨7,1,199⟩ ⟨11,3,323⟩ ⟨19,0,323⟩ :=
  joinB box11_19_45 box11_19_88

lemma box11_19_90 : Empty4 11 19 ⟨3,7,14⟩ ⟨7,1,199⟩ ⟨11,1,323⟩ ⟨19,0,323⟩ :=
  joinJ box11_19_16 box11_19_89

lemma box11_19_91 : Empty4 11 19 ⟨3,7,14⟩ ⟨7,1,199⟩ ⟨11,0,323⟩ ⟨19,0,323⟩ :=
  joinJ (proofBox box11_19_5) box11_19_90

lemma box11_19_92 : Empty4 11 19 ⟨3,7,14⟩ ⟨7,0,199⟩ ⟨11,0,323⟩ ⟨19,0,323⟩ :=
  joinB (proofBox box11_19_4) box11_19_91

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_19_93 : checkedBox 11 19 15 1050 0 0 0 0 0 323 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_19_94 : checkedBox 11 19 15 1050 0 0 1 2 0 323 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_19_95 : checkedBox 11 19 15 30 0 0 3 323 0 323 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_19_96 : checkedBox 11 19 31 1050 0 0 3 323 0 0 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_19_97 : checkedBox 11 19 31 1050 0 0 3 323 1 2 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_19_98 : checkedBox 11 19 31 1050 0 0 3 6 3 323 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_19_99 : checkedBox 11 19 31 61 0 0 7 323 3 323 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_19_100 : checkedBox 11 19 62 1050 0 0 7 323 3 6 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_19_101 : checkedBox 11 19 62 1050 0 0 7 323 7 323 = true := by decide +kernel

lemma box11_19_102 : Empty4 11 19 ⟨3,62,1050⟩ ⟨7,0,0⟩ ⟨11,7,323⟩ ⟨19,3,323⟩ :=
  joinI (proofBox box11_19_100) (proofBox box11_19_101)

lemma box11_19_103 : Empty4 11 19 ⟨3,31,1050⟩ ⟨7,0,0⟩ ⟨11,7,323⟩ ⟨19,3,323⟩ :=
  joinA (proofBox box11_19_99) box11_19_102

lemma box11_19_104 : Empty4 11 19 ⟨3,31,1050⟩ ⟨7,0,0⟩ ⟨11,3,323⟩ ⟨19,3,323⟩ :=
  joinJ (proofBox box11_19_98) box11_19_103

lemma box11_19_105 : Empty4 11 19 ⟨3,31,1050⟩ ⟨7,0,0⟩ ⟨11,3,323⟩ ⟨19,1,323⟩ :=
  joinI (proofBox box11_19_97) box11_19_104

lemma box11_19_106 : Empty4 11 19 ⟨3,31,1050⟩ ⟨7,0,0⟩ ⟨11,3,323⟩ ⟨19,0,323⟩ :=
  joinI (proofBox box11_19_96) box11_19_105

lemma box11_19_107 : Empty4 11 19 ⟨3,15,1050⟩ ⟨7,0,0⟩ ⟨11,3,323⟩ ⟨19,0,323⟩ :=
  joinA (proofBox box11_19_95) box11_19_106

lemma box11_19_108 : Empty4 11 19 ⟨3,15,1050⟩ ⟨7,0,0⟩ ⟨11,1,323⟩ ⟨19,0,323⟩ :=
  joinJ (proofBox box11_19_94) box11_19_107

lemma box11_19_109 : Empty4 11 19 ⟨3,15,1050⟩ ⟨7,0,0⟩ ⟨11,0,323⟩ ⟨19,0,323⟩ :=
  joinJ (proofBox box11_19_93) box11_19_108

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_19_110 : checkedBox 11 19 15 30 1 199 0 0 0 323 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_19_111 : checkedBox 11 19 31 1050 1 2 0 0 0 323 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_19_112 : checkedBox 11 19 31 1050 3 199 0 0 0 0 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_19_113 : checkedBox 11 19 31 1050 3 199 0 0 1 2 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_19_114 : checkedBox 11 19 31 61 3 6 0 0 3 323 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_19_115 : checkedBox 11 19 31 61 7 199 0 0 3 323 = true := by decide +kernel

lemma box11_19_116 : Empty4 11 19 ⟨3,31,61⟩ ⟨7,3,199⟩ ⟨11,0,0⟩ ⟨19,3,323⟩ :=
  joinB (proofBox box11_19_114) (proofBox box11_19_115)

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_19_117 : checkedBox 11 19 62 1050 3 199 0 0 3 323 = true := by decide +kernel

lemma box11_19_118 : Empty4 11 19 ⟨3,31,1050⟩ ⟨7,3,199⟩ ⟨11,0,0⟩ ⟨19,3,323⟩ :=
  joinA box11_19_116 (proofBox box11_19_117)

lemma box11_19_119 : Empty4 11 19 ⟨3,31,1050⟩ ⟨7,3,199⟩ ⟨11,0,0⟩ ⟨19,1,323⟩ :=
  joinI (proofBox box11_19_113) box11_19_118

lemma box11_19_120 : Empty4 11 19 ⟨3,31,1050⟩ ⟨7,3,199⟩ ⟨11,0,0⟩ ⟨19,0,323⟩ :=
  joinI (proofBox box11_19_112) box11_19_119

lemma box11_19_121 : Empty4 11 19 ⟨3,31,1050⟩ ⟨7,1,199⟩ ⟨11,0,0⟩ ⟨19,0,323⟩ :=
  joinB (proofBox box11_19_111) box11_19_120

lemma box11_19_122 : Empty4 11 19 ⟨3,15,1050⟩ ⟨7,1,199⟩ ⟨11,0,0⟩ ⟨19,0,323⟩ :=
  joinA (proofBox box11_19_110) box11_19_121

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_19_123 : checkedBox 11 19 15 30 1 2 1 2 0 323 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_19_124 : checkedBox 11 19 15 30 3 199 1 2 0 0 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_19_125 : checkedBox 11 19 15 30 3 199 1 2 1 2 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_19_126 : checkedBox 11 19 15 20 3 6 1 2 3 323 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_19_127 : checkedBox 11 19 15 20 7 199 1 2 3 323 = true := by decide +kernel

lemma box11_19_128 : Empty4 11 19 ⟨3,15,20⟩ ⟨7,3,199⟩ ⟨11,1,2⟩ ⟨19,3,323⟩ :=
  joinB (proofBox box11_19_126) (proofBox box11_19_127)

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_19_129 : checkedBox 11 19 21 30 3 199 1 2 3 323 = true := by decide +kernel

lemma box11_19_130 : Empty4 11 19 ⟨3,15,30⟩ ⟨7,3,199⟩ ⟨11,1,2⟩ ⟨19,3,323⟩ :=
  joinA box11_19_128 (proofBox box11_19_129)

lemma box11_19_131 : Empty4 11 19 ⟨3,15,30⟩ ⟨7,3,199⟩ ⟨11,1,2⟩ ⟨19,1,323⟩ :=
  joinI (proofBox box11_19_125) box11_19_130

lemma box11_19_132 : Empty4 11 19 ⟨3,15,30⟩ ⟨7,3,199⟩ ⟨11,1,2⟩ ⟨19,0,323⟩ :=
  joinI (proofBox box11_19_124) box11_19_131

lemma box11_19_133 : Empty4 11 19 ⟨3,15,30⟩ ⟨7,1,199⟩ ⟨11,1,2⟩ ⟨19,0,323⟩ :=
  joinB (proofBox box11_19_123) box11_19_132

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_19_134 : checkedBox 11 19 31 1050 1 2 1 2 0 323 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_19_135 : checkedBox 11 19 31 1050 3 199 1 2 0 323 = true := by decide +kernel

lemma box11_19_136 : Empty4 11 19 ⟨3,31,1050⟩ ⟨7,1,199⟩ ⟨11,1,2⟩ ⟨19,0,323⟩ :=
  joinB (proofBox box11_19_134) (proofBox box11_19_135)

lemma box11_19_137 : Empty4 11 19 ⟨3,15,1050⟩ ⟨7,1,199⟩ ⟨11,1,2⟩ ⟨19,0,323⟩ :=
  joinA box11_19_133 box11_19_136

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_19_138 : checkedBox 11 19 15 30 1 2 3 323 0 0 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_19_139 : checkedBox 11 19 15 30 1 2 3 323 1 2 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_19_140 : checkedBox 11 19 15 30 1 2 3 6 3 323 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_19_141 : checkedBox 11 19 15 30 1 2 7 323 3 323 = true := by decide +kernel

lemma box11_19_142 : Empty4 11 19 ⟨3,15,30⟩ ⟨7,1,2⟩ ⟨11,3,323⟩ ⟨19,3,323⟩ :=
  joinJ (proofBox box11_19_140) (proofBox box11_19_141)

lemma box11_19_143 : Empty4 11 19 ⟨3,15,30⟩ ⟨7,1,2⟩ ⟨11,3,323⟩ ⟨19,1,323⟩ :=
  joinI (proofBox box11_19_139) box11_19_142

lemma box11_19_144 : Empty4 11 19 ⟨3,15,30⟩ ⟨7,1,2⟩ ⟨11,3,323⟩ ⟨19,0,323⟩ :=
  joinI (proofBox box11_19_138) box11_19_143

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_19_145 : checkedBox 11 19 15 30 3 199 3 323 0 323 = true := by decide +kernel

lemma box11_19_146 : Empty4 11 19 ⟨3,15,30⟩ ⟨7,1,199⟩ ⟨11,3,323⟩ ⟨19,0,323⟩ :=
  joinB box11_19_144 (proofBox box11_19_145)

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma box11_19_147 : checkedBox 11 19 31 1050 1 199 3 323 0 323 = true := by decide +kernel

lemma box11_19_148 : Empty4 11 19 ⟨3,15,1050⟩ ⟨7,1,199⟩ ⟨11,3,323⟩ ⟨19,0,323⟩ :=
  joinA box11_19_146 (proofBox box11_19_147)

lemma box11_19_149 : Empty4 11 19 ⟨3,15,1050⟩ ⟨7,1,199⟩ ⟨11,1,323⟩ ⟨19,0,323⟩ :=
  joinJ box11_19_137 box11_19_148

lemma box11_19_150 : Empty4 11 19 ⟨3,15,1050⟩ ⟨7,1,199⟩ ⟨11,0,323⟩ ⟨19,0,323⟩ :=
  joinJ box11_19_122 box11_19_149

lemma box11_19_151 : Empty4 11 19 ⟨3,15,1050⟩ ⟨7,0,199⟩ ⟨11,0,323⟩ ⟨19,0,323⟩ :=
  joinB box11_19_109 box11_19_150

lemma box11_19_152 : Empty4 11 19 ⟨3,7,1050⟩ ⟨7,0,199⟩ ⟨11,0,323⟩ ⟨19,0,323⟩ :=
  joinA box11_19_92 box11_19_151

lemma box11_19_153 : Empty4 11 19 ⟨3,3,1050⟩ ⟨7,0,199⟩ ⟨11,0,323⟩ ⟨19,0,323⟩ :=
  joinA (proofBox box11_19_3) box11_19_152

lemma box11_19_154 : Empty4 11 19 ⟨3,1,1050⟩ ⟨7,0,199⟩ ⟨11,0,323⟩ ⟨19,0,323⟩ :=
  joinA (proofBox box11_19_2) box11_19_153

lemma box11_19_155 : Empty4 11 19 ⟨3,0,1050⟩ ⟨7,0,199⟩ ⟨11,0,323⟩ ⟨19,0,323⟩ :=
  joinA (proofBox box11_19_1) box11_19_154

theorem bound11_19 {q a b j i f : ℕ} (h : Situation 11 19 q a b j i f)
    (qt : 320 ≤ q) : False := by
  obtain ⟨va,vb,vj,vi⟩ := full_axes h
  exact box11_19_155 h qt va vb vj vi

end SevenSupport

namespace SevenSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

theorem projected2 : OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1_H3_R1.H2 := by
  intro r p a b j i f grp M G S A B Z T q _ hr rp pq r0 p0 q0 ex ab alt ap a4
    bl b12 jl j4 jm il i4 im fl f4 fm v8 nlim height th eq
  have pairs : Pair r p := by
    simp only [Pair,List.mem_cons,List.not_mem_nil,or_false] at grp ⊢
    omega
  have h := make_situation (q:=q) (a:=a) (b:=b) (j:=j) (i:=i) (f:=f)
    pairs hr rp pq r0 p0 q0 ex ab alt ap a4 bl b12 jl j4 jm il i4 im fl f4 fm v8 nlim height th eq
  rcases grp with ⟨rfl,z⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at z
  rcases z with rfl|rfl|rfl
  · by_cases sm : q < 320
    · exact sweep_empty h sm (good11_13 h.pq h.q0 sm)
    exact bound11_13 h (by omega)
  · by_cases sm : q < 320
    · exact sweep_empty h sm (good11_17 h.pq h.q0 sm)
    exact bound11_17 h (by omega)
  by_cases sm : q < 320
  · exact sweep_empty h sm (good11_19 h.pq h.q0 sm)
  exact bound11_19 h (by omega)

end SevenSupport

theorem OMA.solution : OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1_H3_R1.H2 := SevenSupport.projected2
