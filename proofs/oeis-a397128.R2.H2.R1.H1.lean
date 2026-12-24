import OMAReductions.R_oeis_a397128_R2_H2_R1

-- Credit: @a458312
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/167262
-- Source: https://oeis.org/A397128

/-!
No pair of primes is shattered by the incomplete supports.
The propagation idea is due to @vavo (22 December, root board).
The proof that some support is complete uses the 4p or 9p strategy
of @brennanmceachran. See also @Ho2ru on prime appearances.
The proof of the local greedy rule and support order in the parent
reduction is due to @jh005479-sudo.
-/

namespace PrimePairs
open OMA.S_oeis_a397128 ParallelPrimeRuns Finset Filter
noncomputable section
open scoped Classical

abbrev F (m : ℕ) := m.primeFactors
def Feasible (T : Finset ℕ) : Prop := 2 ≤ T.card ∧ ∀ p ∈ T, Nat.Prime p
def Missing (a : ℕ → ℕ) (T : Finset ℕ) : Prop :=
  ∃ x : ℕ, S x ∧ F x = T ∧ x ∉ Set.range a
def Fits (a : ℕ → ℕ) (i : ℕ) (T : Finset ℕ) : Prop :=
  ∀ p ∈ F (a (i-1)), 0 < i → (p ∈ T ↔ i=1 ∨ p ∉ F (a (i-2)))

variable {a : ℕ → ℕ} {i p m : ℕ} {T : Finset ℕ}

lemma mem_of_prime (hp : Nat.Prime p) (hm : 0 < m) : p ∈ F m ↔ p ∣ m :=
  by simp [F, Nat.mem_primeFactors,hp,hm.ne']

lemma good (hs : S m) : Feasible (F m) :=
  (possible_prime_supports (F m)).mp ⟨_,hs,rfl⟩

lemma fit_actual (ha : IsLexLeast a) (i : ℕ) : Fits a i (F (a i)) := by
  have h := (admissible_next_iff a ha.1 i (a i)).mp (by
    obtain ⟨g,hg,hp,he⟩ := finite_prefix_completion a ha.1 (i+1)
    exact ⟨g,hg,hp,he i (by omega),fun j hj => he j (by omega)⟩)
  intro p hp hi
  have pp := Nat.prime_of_mem_primeFactors hp
  rw [mem_of_prime pp (ha.1.2.1 _).1,mem_of_prime pp (ha.1.2.1 _).1]
  exact h.2.2 p pp hi (Nat.dvd_of_mem_primeFactors hp)

lemma greedy (ha : IsLexLeast a) (hm : S m) (unused : ∀ j < i, a j ≠ m)
    (step : Fits a i (F m)) : a i ≤ m := by
  apply local_greedy_minimum a ha i m hm unused
  intro p hp hi h
  rw [← mem_of_prime hp hm.1,← mem_of_prime hp (ha.1.2.1 (i-2)).1]
  exact step p ((mem_of_prime hp (ha.1.2.1 _).1).mpr h) hi

lemma fits_of_agree (ha : IsLexLeast a)
    (agree : ∀ p ∈ F (a (i-1)), p ∈ T ↔ p ∈ F (a i)) :
    Fits a i T := by
  intro p hp hi
  exact (agree p hp).trans (fit_actual ha i p hp hi)

lemma forbid (ha : IsLexLeast a) (bad : Missing a T) :
    ∀ᶠ i in atTop, ¬ Fits a i T := by
  obtain ⟨m,hm,rfl,miss⟩ := bad
  by_contra fail
  apply miss
  refine ((local_support_criterion a ha m hm).mpr ?_) m hm rfl
  intro N
  obtain ⟨i,fit,hi⟩ := ((show ∃ᶠ i in atTop, Fits a i (F m) from fail).and_eventually
    (eventually_gt_atTop N)).exists
  refine ⟨i,hi,?_⟩
  intro p hp hi h
  rw [← mem_of_prime hp hm.1,← mem_of_prime hp (ha.1.2.1 (i-2)).1]
  exact fit p ((mem_of_prime hp (ha.1.2.1 _).1).mpr h) hi

lemma forbid_bounded (ha : IsLexLeast a) (U : Finset ℕ) :
    ∀ᶠ i in atTop, ∀ T ⊆ U, Missing a T → ¬ Fits a i T := by
  have h : ∀ᶠ i in atTop, ∀ T ∈ U.powerset, Missing a T → ¬ Fits a i T := by
    refine (eventually_all_finset _).mpr ?_
    intro T _
    by_cases miss : Missing a T
    · exact (forbid ha miss).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => False.elim (miss h)
  exact h.mono fun _ h T sub => h T (mem_powerset.mpr sub)

lemma missing_of_rare (ha : IsLexLeast a) (hT : Feasible T)
    (rare : ∀ᶠ i in atTop, F (a i) ≠ T) : Missing a T := by
  obtain ⟨m,hm,rfl⟩ := (possible_prime_supports T).mpr hT
  by_contra no
  have h : ∀ x : ℕ, S x → F x = F m → ∃ i, a i=x := by
    intro x hx he
    by_contra miss
    exact no ⟨x,hx,he,miss⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 rare
  obtain ⟨i,hi,hf⟩ := (coverage_of_each_prime_support a ha m hm).mp h ((range N).sup a)
  have hn : N ≤ i := le_of_not_gt fun hlt => hi.not_ge (le_sup (mem_range.mpr hlt))
  exact hN i hn hf

end
end PrimePairs

namespace PrimePairs
open OMA.S_oeis_a397128 ParallelPrimeRuns Finset Filter
noncomputable section
open scoped Classical

/-- The incomplete supports realize every trace on X. -/
def Shatters (a : ℕ → ℕ) (X : Finset ℕ) : Prop :=
  ∀ B ⊆ X, ∃ Y : Finset ℕ, Missing a Y ∧ Y ∩ X = B

variable {a : ℕ → ℕ} {X W : Finset ℕ}

lemma witnesses (h : Shatters a X) :
    ∃ W : Finset ℕ, X ⊆ W ∧ ∀ B ⊆ X, ∃ Y ⊆ W, Missing a Y ∧ Y ∩ X = B := by
  have he : ∀ᶠ n in atTop, ∀ B ∈ X.powerset,
      ∃ Y ⊆ range n, Missing a Y ∧ Y ∩ X = B := by
    refine (eventually_all_finset _).mpr ?_
    intro B hB
    obtain ⟨Y,miss,eq⟩ := h B (mem_powerset.mp hB)
    obtain ⟨m,hm⟩ := exists_nat_subset_range Y
    exact (eventually_ge_atTop m).mono fun n hn =>
      ⟨Y,hm.trans (range_mono hn),miss,eq⟩
  obtain ⟨n,hn⟩ := he.exists
  exact ⟨X ∪ range n,subset_union_left,fun B hB => by
    obtain ⟨Y,hY,miss,eq⟩ := hn B (mem_powerset.mpr hB)
    exact ⟨Y,hY.trans subset_union_right,miss,eq⟩⟩

/-- If the previous support meets the current one only inside U and
U is contained in the current support, then U was admissible too. -/
lemma fit_smaller {T : Finset ℕ} {i : ℕ} (ha : IsLexLeast a)
    (lo : F (a (i-1)) ∩ F (a i) ⊆ T) (hi : T ⊆ F (a i)) : Fits a i T := by
  apply fits_of_agree ha
  intro p hp
  exact ⟨fun h => hi h, fun h => lo (mem_inter.mpr ⟨hp,h⟩)⟩

lemma fit_after {U : Finset ℕ} {i : ℕ} (hi : 0 < i)
    (eq : U ∩ F (a i) = F (a i) \ F (a (i-1))) : Fits a (i+1) U := by
  intro p hp _
  rw [Nat.add_sub_cancel] at hp
  rw [show i+1-2 = i-1 by omega,or_iff_right (by omega : i+1 ≠ 1)]
  constructor
  · intro hu
    have hh : p ∈ U ∩ F (a i) := mem_inter.mpr ⟨hu,hp⟩
    rw [eq] at hh
    exact (mem_sdiff.mp hh).2
  · intro hn
    have hh : p ∈ F (a i) \ F (a (i-1)) := mem_sdiff.mpr ⟨hp,hn⟩
    rw [← eq] at hh
    exact (mem_inter.mp hh).1

/-- The fresh-prime propagation argument of @vavo (22 December, root
problem board). The same finite family of witnesses suffices for every
number of fresh primes. -/
theorem propagate (ha : IsLexLeast a) (hx : Feasible X)
    (hw : X ⊆ W) (hits : ∀ B ⊆ X, ∃ Y ⊆ W, Missing a Y ∧ Y ∩ X = B)
    (E : Finset ℕ) (he : ∀ p ∈ E, Nat.Prime p) (hdis : Disjoint E W) :
    Missing a (X ∪ E) := by
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    have feasible : Feasible (X ∪ E) := by
      refine ⟨le_trans hx.1 (card_le_card subset_union_left),?_⟩
      intro p hp
      exact (mem_union.mp hp).elim (hx.2 p) (he p)
    apply missing_of_rare ha feasible
    obtain ⟨N,hN⟩ := eventually_atTop.1 (forbid_bounded ha (W ∪ E))
    filter_upwards [eventually_gt_atTop N] with i hi
    intro eq
    have old : E ⊆ F (a (i-1)) := by
      intro r hr
      by_contra absent
      have sub : X ∪ E.erase r ⊆ W ∪ E := union_subset_union hw (erase_subset _ _)
      have smaller := ih (E.erase r) (erase_ssubset hr)
        (fun p h => he p (mem_of_mem_erase h)) (Disjoint.mono_left (erase_subset _ _) hdis)
      refine hN i hi.le _ sub smaller (fit_smaller ha ?_ ?_)
      · rw [eq]
        intro p hp
        obtain ⟨h₁,h₂⟩ := mem_inter.mp hp
        rcases mem_union.mp h₂ with h|h
        · exact mem_union_left _ h
        · exact mem_union_right _ (mem_erase.mpr ⟨by rintro rfl; contradiction,h⟩)
      · rw [eq]
        exact union_subset_union (Subset.refl _) (erase_subset _ _)
    let B := F (a i) \ F (a (i-1))
    have bx : B ⊆ X := by
      intro p hp
      obtain ⟨h,h'⟩ := mem_sdiff.mp hp
      rw [eq] at h
      exact (mem_union.mp h).resolve_right (fun k => h' (old k))
    obtain ⟨Y,hy,miss,trace⟩ := hits B bx
    refine hN (i+1) (by omega) Y (hy.trans subset_union_left) miss
      (fit_after (by omega) ?_)
    change Y ∩ F (a i) = B
    rw [← trace,eq]
    ext p
    have hn : p ∈ Y → p ∉ E :=
      fun hp he => disjoint_left.mp hdis he (hy hp)
    simp only [mem_inter,mem_union]
    tauto

end
end PrimePairs

namespace PrimePairs
open OMA.S_oeis_a397128 ParallelPrimeRuns Finset Filter
noncomputable section
open scoped Classical

variable {a : ℕ → ℕ} {X Y T W : Finset ℕ}

lemma extend_good (hx : Feasible X) (h : ∀ p ∈ Y, Nat.Prime p) :
    Feasible (X ∪ Y) := by
  refine ⟨le_trans hx.1 (card_le_card subset_union_left),?_⟩
  intro p hp
  exact (mem_union.mp hp).elim (hx.2 p) (h p)

lemma disjoint_trace (h : Disjoint X T) (sub : Y ⊆ T) :
    (X ∪ Y) ∩ T = Y := by
  ext p
  simp only [mem_union,mem_inter]
  exact ⟨fun h' => h'.1.resolve_left (fun f => disjoint_left.mp h f h'.2),
    fun hy => ⟨Or.inr hy,sub hy⟩⟩

lemma fresh (W : Finset ℕ) : ∃ T : Finset ℕ, Feasible T ∧ Disjoint T W := by
  obtain ⟨p,hp,pp⟩ := Nat.exists_infinite_primes (W.sup id + 1)
  obtain ⟨q,hq,pq⟩ := Nat.exists_infinite_primes (p+1)
  refine ⟨{p,q},⟨by simp [show p ≠ q by omega],?_⟩,?_⟩
  · intro r hr
    simp only [mem_insert,mem_singleton] at hr
    rcases hr with rfl|rfl <;> assumption
  · refine disjoint_left.mpr ?_
    intro r hr hw
    have le : r ≤ W.sup id := le_sup (f:=id) hw
    simp only [mem_insert,mem_singleton] at hr
    omega

lemma shattered_missing (ha : IsLexLeast a) (hx : Feasible X) (h : Shatters a X) :
    Missing a X := by
  obtain ⟨W,hw,hh⟩ := witnesses h
  simpa using propagate ha hx hw hh ∅ (by simp) (by simp)

/-- Amplification. Once any feasible support is shattered, *every*
feasible support is incomplete. First work away from the finite witnesses,
then use two fresh pairs to reproduce arbitrary traces on the target. -/
theorem amplify (ha : IsLexLeast a) (hx : Feasible X) (h : Shatters a X)
    (ht : Feasible T) : Missing a T := by
  obtain ⟨W,hw,hh⟩ := witnesses h
  have far (U : Finset ℕ) (hu : Feasible U) (hd : Disjoint U W) : Missing a U := by
    apply shattered_missing ha hu
    intro B hB
    refine ⟨X ∪ B,propagate ha hx hw hh B (fun p hp => hu.2 p (hB hp))
      (Disjoint.mono_left hB hd),?_⟩
    exact disjoint_trace (Disjoint.mono_left hw hd.symm) hB
  obtain ⟨Y,hy,yd⟩ := fresh (W ∪ T)
  obtain ⟨Z,hz,zd⟩ := fresh (W ∪ T ∪ Y)
  obtain ⟨yw,yt⟩ := disjoint_union_right.mp yd
  obtain ⟨zw',zy⟩ := disjoint_union_right.mp zd
  obtain ⟨zw,zt⟩ := disjoint_union_right.mp zw'
  have traces : ∀ C ⊆ Y, ∃ U ⊆ Y ∪ Z, Missing a U ∧ U ∩ Y = C := by
    intro C hc
    refine ⟨Z ∪ C,union_subset subset_union_right (hc.trans subset_union_left),?_,disjoint_trace zy hc⟩
    exact far _ (extend_good hz (fun p hp => hy.2 p (hc hp)))
      (disjoint_union_left.mpr ⟨zw,Disjoint.mono_left hc yw⟩)
  apply shattered_missing ha ht
  intro B hB
  exact ⟨Y ∪ B,propagate ha hy subset_union_left traces B (fun p hp => ht.2 p (hB hp))
    (Disjoint.mono_left hB (disjoint_union_right.mpr ⟨yt.symm,zt.symm⟩)),
      disjoint_trace yt hB⟩

end
end PrimePairs

namespace PrimePairs
open OMA.S_oeis_a397128 ParallelPrimeRuns Finset Filter
noncomputable section
open scoped Classical

/-- At most two exceptions to a small bound on the prime factors, both
inherited from the previous term. -/
def Short (a : ℕ → ℕ) (i : ℕ) : Prop :=
  ∃ U : Finset ℕ, U ⊆ F (a (i-1)) ∧ U.card ≤ 2 ∧
    ∀ q ∈ F (a i), q ∉ U → q ≤ 27

def AllMissing (a : ℕ → ℕ) : Prop :=
  ∀ T : Finset ℕ, Feasible T → Missing a T

variable {a : ℕ → ℕ} {i p : ℕ}

lemma small_fits (h : Short a i) (hi : 0 < i) :
    ∃ T ⊆ range 42, Feasible T ∧ Fits a (i+1) T := by
  obtain ⟨U,hu,hc,small⟩ := h
  let V : Finset ℕ := {29,31,37,41}
  have goodV : ∀ p ∈ V, Nat.Prime p ∧ 27 < p ∧ p < 42 := by decide
  let Y := V \ U
  have large : 2 ≤ Y.card := by
    have le : V ⊆ Y ∪ U := by
      intro p hp
      by_cases h : p ∈ U
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hp,h⟩)
    have bd := (card_le_card le).trans (card_union_le _ _)
    have vc : V.card = 4 := by decide
    omega
  let B := F (a i) \ F (a (i-1))
  have bsmall : ∀ p ∈ B, p ≤ 27 := by
    intro p hp
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hp
    exact small p h₁ (fun f => h₂ (hu f))
  refine ⟨Y ∪ B,?_,⟨large.trans (card_le_card subset_union_left),?_⟩,fit_after hi ?_⟩
  · intro p hp
    rw [mem_range]
    rcases mem_union.mp hp with h|h
    · exact (goodV p (mem_sdiff.mp h).1).2.2
    · have := bsmall p h; omega
  · intro p hp
    rcases mem_union.mp hp with h|h
    · exact (goodV p (mem_sdiff.mp h).1).1
    · exact Nat.prime_of_mem_primeFactors (mem_sdiff.mp h).1
  · refine disjoint_trace (disjoint_left.mpr ?_) sdiff_subset
    intro p hp hm
    obtain ⟨hv,hn⟩ := mem_sdiff.mp hp
    exact (goodV p hv).2.1.not_ge (small p hm hn)

lemma bounded_short (ha : IsLexLeast a) (bad : AllMissing a) :
    ∃ C : ℕ, ∀ i : ℕ, Short a i → a i ≤ C := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (forbid_bounded ha (range 42))
  refine ⟨(range (N+1)).sup a,?_⟩
  intro i hi
  by_cases le : i < N+1
  · exact le_sup (mem_range.mpr le)
  obtain ⟨T,ht,hg,ok⟩ := small_fits hi (by omega)
  exact (hN (i+1) (by omega) T ht (bad T hg) ok).elim

lemma big_debut (ha : IsLexLeast a) (bad : AllMissing a) (L : ℕ) :
    ∃ i p : ℕ, 0 < i ∧ L < p ∧ p ∈ F (a i) ∧ ∀ j < i, p ∉ F (a j) := by
  let T := range (L+a 0+1)
  have ex : ∃ i : ℕ, ¬ F (a i) ⊆ T := by
    obtain ⟨i,hi⟩ := (forbid_bounded ha T).exists
    exact ⟨i,fun h => hi _ h (bad _ (good (ha.1.2.1 i))) (fit_actual ha i)⟩
  let i := Nat.find ex
  obtain ⟨p,hp,hout⟩ := not_subset.mp (Nat.find_spec ex)
  have hpi : p ∈ F (a i) := hp
  have pl : L+a 0+1 ≤ p := le_of_not_gt (fun h => hout (mem_range.mpr h))
  have hi : 0 < i := by
    by_contra! h
    rw [show i=0 by omega] at hpi
    have := Nat.le_of_dvd (ha.1.2.1 0).1 (Nat.dvd_of_mem_primeFactors hpi)
    omega
  refine ⟨i,p,hi,by omega,hpi,?_⟩
  intro j hj h
  exact Nat.find_min ex hj (fun sub => hout (sub h))

end
end PrimePairs

namespace PrimePairs
open OMA.S_oeis_a397128 ParallelPrimeRuns Finset Filter
noncomputable section
open scoped Classical

variable {a : ℕ → ℕ} {i p u v d : ℕ}

lemma letter (hp : Nat.Prime p) (hd : 0 < d) (lt : d < p)
    (hs : ¬ Squarefree d) : S (d*p) := by
  refine ⟨Nat.mul_pos hd hp.pos,fun h => hs (h.squarefree_of_dvd (dvd_mul_right _ _)),?_⟩
  intro h
  have hh := h p hp (dvd_mul_left _ _)
  rw [sq] at hh
  exact lt.not_ge (Nat.le_of_dvd hd (Nat.dvd_of_mul_dvd_mul_right hp.pos hh))

lemma shape (hp : Nat.Prime p) (hu : Nat.Prime u) {k : ℕ} (hk : k ≠ 0) :
    F (u^k*p) = {u,p} := by
  simp [F, Nat.primeFactors_mul (pow_ne_zero _ hu.ne_zero) hp.ne_zero,
    Nat.primeFactors_pow _ hk,hu.primeFactors,hp.primeFactors]

lemma shared_small (ha : IsLexLeast a) (hp : p ∈ F (a i))
    (old : p ∈ F (a (i-1))) (le : a i ≤ 27*p) : Short a i := by
  refine ⟨{p},singleton_subset_iff.mpr old,by simp,?_⟩
  intro q hq hne
  obtain ⟨m,eq⟩ := Nat.dvd_of_mem_primeFactors hp
  have pp := Nat.prime_of_mem_primeFactors hp
  rw [eq,mul_comm] at le
  have hm := Nat.le_of_mul_le_mul_right le pp.pos
  have pm : 0 < m := by have h := (ha.1.2.1 i).1; rw [eq] at h; exact Nat.pos_of_mul_pos_left h
  have he := Nat.dvd_of_mem_primeFactors hq
  rw [eq] at he
  rcases (Nat.prime_of_mem_primeFactors hq).dvd_mul.mp he with h|h
  · have := (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hq) pp).mp h
    exact (hne (mem_singleton.mpr this)).elim
  · exact (Nat.le_of_dvd pm h).trans hm

lemma twice (ha : IsLexLeast a) (hi : 0 < i)
    (hp : p ∈ F (a i)) (fresh : p ∉ F (a (i-1))) : p ∈ F (a (i+1)) := by
  exact (fit_actual ha (i+1) p (by simpa using hp) (by omega)).mpr
    (Or.inr (by rwa [show i+1-2 = i-1 by omega]))

lemma finish_run (ha : IsLexLeast a) (hi : 0 < i)
    (hp : p ∈ F (a i)) (old : p ∈ F (a (i-1))) : p ∉ F (a (i+1)) := by
  intro h
  have hh := (fit_actual ha (i+1) p (by simpa using hp) (by omega)).mp h
  rw [show i+1-2 = i-1 by omega] at hh
  exact (hh.resolve_left (by omega)) old

lemma short_bounds {C : ℕ} (ha : IsLexLeast a) (bd : ∀ i, Short a i → a i ≤ C)
    (hp : p ∈ F (a i)) (old : p ∈ F (a (i-1))) (le : a i ≤ 27*p) :
    p ≤ C :=
  (Nat.le_of_dvd (ha.1.2.1 i).1 (Nat.dvd_of_mem_primeFactors hp)).trans
    (bd _ (shared_small ha hp old le))

end
end PrimePairs

namespace PrimePairs
open OMA.S_oeis_a397128 ParallelPrimeRuns Finset Filter
noncomputable section
open scoped Classical

variable {a : ℕ → ℕ} {i p u v C : ℕ}

lemma prime_power_label (hp : Nat.Prime p) (hu : Nat.Prime u) {k : ℕ}
    (hk : 2 ≤ k) (hle : u^k < p) : S (u^k*p) := by
  refine letter hp (pow_pos hu.pos _) hle ?_
  intro h
  apply (Nat.squarefree_iff_prime_squarefree.mp h) u hu
  rw [← sq]
  exact pow_dvd_pow _ hk

lemma first_pair (ha : IsLexLeast a) (bd : ∀ i, Short a i → a i ≤ C)
    (hp : Nat.Prime p) (high : 27 < p) (hi : 0 < i)
    (hu : Nat.Prime u) (hv : Nat.Prime v) (ne : u ≠ v)
    (lu : u^3 ≤ 27) (lv : v^2 ≤ 27) (eq : a i = u^2*p)
    (first : ∀ j < i, a j ≠ v^2*p) : p ≤ C := by
  have shapei : F (a i) = {u,p} := by rw [eq,shape hp hu (by decide : 2 ≠ 0)]
  have l₂ : u^2 < u^3 := pow_lt_pow_right₀ hu.one_lt (by decide)
  have ul : u < p := by
    have := Nat.le_self_pow (by decide : 2 ≠ 0) u
    omega
  have vl : v < p := by
    have := Nat.le_self_pow (by decide : 2 ≠ 0) v
    omega
  have hpi : p ∈ F (a i) := by simp [shapei]
  by_cases old : p ∈ F (a (i-1))
  · exact short_bounds ha bd hpi old (by rw [eq]; exact Nat.mul_le_mul_right p (by omega))
  refine short_bounds (i:=i+1) ha bd (twice ha hi hpi old) (by simpa using hpi) ?_
  by_cases shared : u ∈ F (a (i-1))
  · have diff : v^2 ≠ u^2 := by
      intro e
      exact ne (by nlinarith [hu.pos,hv.pos])
    refine (greedy ha (i:=i+1) (prime_power_label hp hv (by decide : 2 ≤ 2) (by omega)) ?_
      (fit_after hi ?_)).trans (Nat.mul_le_mul_right p lv)
    · intro j hj
      by_cases ji : j = i
      · subst j
        rw [eq]
        exact fun e => diff (Nat.eq_of_mul_eq_mul_right hp.pos e.symm)
      · exact first j (by omega)
    · rw [shape hp hv (by decide : 2 ≠ 0),shapei]
      ext r
      by_cases h : r = u
      · subst r; simp [shared,ne,ul.ne]
      by_cases h' : r = p
      · subst r; simp [old]
      simp [h,h']
  · refine (greedy ha (i:=i+1) (prime_power_label hp hu (by decide : 2 ≤ 3) (by omega)) ?_
      (fit_after hi ?_)).trans (Nat.mul_le_mul_right p lu)
    · intro j hj ej
      have le : a i < a j := by rw [eq,ej]; exact Nat.mul_lt_mul_of_pos_right l₂ hp.pos
      have supp : F (a i) = F (a j) := by
        rw [shapei,ej,shape hp hu (by decide : 3 ≠ 0)]
      obtain ⟨k,hk,hk'⟩ := smaller_values_already_occur a ha j (a i) (ha.1.2.1 i)
        (by
          intro r hr
          rw [← mem_of_prime hr (ha.1.2.1 i).1,← mem_of_prime hr (ha.1.2.1 j).1,supp]) le
      have := ha.1.1 hk'
      omega
    · rw [shape hp hu (by decide : 3 ≠ 0),shapei]
      ext r
      by_cases h : r = u
      · subst r; simp [shared]
      by_cases h' : r = p
      · subst r; simp [old]
      simp [h,h']

lemma four_nine (ha : IsLexLeast a) (bd : ∀ i, Short a i → a i ≤ C)
    (hp : Nat.Prime p) (high : 27 < p) (big : a 0 < p)
    (seen : ∃ j, a j = 4*p ∨ a j = 9*p) : p ≤ C := by
  let i := Nat.find seen
  have eq : a i = 4*p ∨ a i = 9*p := Nat.find_spec seen
  have hi : 0 < i := by
    by_contra! h
    rw [show i=0 by omega] at eq
    omega
  rcases eq with eq|eq
  · exact first_pair ha bd hp high hi Nat.prime_two Nat.prime_three (by decide) (by decide)
      (by decide) eq (fun j hj h => Nat.find_min seen hj (.inr h))
  · exact first_pair ha bd hp high hi Nat.prime_three Nat.prime_two (by decide) (by decide)
      (by decide) eq (fun j hj h => Nat.find_min seen hj (.inl h))

end
end PrimePairs

namespace PrimePairs
open OMA.S_oeis_a397128 ParallelPrimeRuns Finset Filter
noncomputable section
open scoped Classical

/-- No earlier compatible value contains p. This applies both at
its first appearance and on certain second appearances. -/
def Unused (a : ℕ → ℕ) (i p : ℕ) : Prop :=
  p ∈ F (a i) ∧ ∀ m : ℕ, S m → p ∈ F m → Fits a i (F m) → ∀ j < i, a j ≠ m

variable {a : ℕ → ℕ} {i p u v : ℕ} {D : Finset ℕ}

lemma product_pos (h : ∀ p ∈ D, Nat.Prime p) : 0 < ∏ p ∈ D, p :=
  prod_pos fun p hp => (h p hp).pos

lemma basic_letter (h : ∀ p ∈ D, Nat.Prime p) (hu : u ∈ D) (hp : p ∈ D)
    (diff : u ≠ p) :
    S (u * ∏ q ∈ D, q) ∧ F (u * ∏ q ∈ D, q) = D := by
  have pu := h u hu
  have pp := h p hp
  have pos := product_pos h
  have supp : F (u * ∏ q ∈ D, q) = D := by
    rw [F,Nat.primeFactors_mul pu.ne_zero pos.ne',pu.primeFactors,Nat.primeFactors_prod h]
    simp [hu]
  refine ⟨⟨Nat.mul_pos pu.pos pos,?_,?_⟩,supp⟩
  · intro sf
    apply (Nat.squarefree_iff_prime_squarefree.mp sf) u pu
    exact Nat.mul_dvd_mul_left u (dvd_prod_of_mem (fun r : ℕ => r) hu)
  · intro pow
    have split : p * (∏ q ∈ D.erase p, q) = ∏ q ∈ D, q := mul_prod_erase _ (fun x : ℕ => x) hp
    have div := pow p pp ((mem_of_prime pp (Nat.mul_pos pu.pos pos)).mp (by rw [supp]; exact hp))
    rw [sq,←split,mul_left_comm u p] at div
    have d := Nat.dvd_of_mul_dvd_mul_left pp.pos div
    rcases pp.dvd_mul.mp d with d|d
    · exact diff ((Nat.prime_dvd_prime_iff_eq pp pu).mp d).symm
    · have h' : ∀ q ∈ D.erase p, Nat.Prime q := fun q hq => h q (mem_of_mem_erase hq)
      have fp := Nat.mem_primeFactors.mpr ⟨pp,d,(product_pos h').ne'⟩
      rw [Nat.primeFactors_prod h'] at fp
      exact notMem_erase _ _ fp

/-- At a fresh occurrence of p, deleting any other new prime v
bigger than a second available prime u gives a smaller legal value. -/
lemma trim (ha : IsLexLeast a) (free : Unused a i p)
    (hv : v ∈ F (a i) \ F (a (i-1))) (vp : v ≠ p)
    (hu : u ∈ F (a i)) (up : u ≠ p) : v ≤ u := by
  by_contra! h
  have hD : ∀ q ∈ (F (a i)).erase v, Nat.Prime q :=
    fun q hq => Nat.prime_of_mem_primeFactors (mem_of_mem_erase hq)
  have pd := mem_erase.mpr ⟨vp.symm,free.1⟩
  obtain ⟨hl,eq⟩ := basic_letter hD (mem_erase.mpr ⟨h.ne,hu⟩) pd up
  have fit : Fits a i ((F (a i)).erase v) := by
    refine fit_smaller ha ?_ (erase_subset _ _)
    intro q hq
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hq
    exact mem_erase.mpr ⟨fun e => (mem_sdiff.mp hv).2 (e ▸ h₁),h₂⟩
  rw [← eq] at pd fit
  have le := greedy ha hl (free.2 _ hl pd fit) fit
  have lt := Nat.mul_lt_mul_of_pos_right h (product_pos hD)
  rw [mul_prod_erase _ (fun x : ℕ => x) (mem_sdiff.mp hv).1] at lt
  exact (not_lt_of_ge ((Nat.le_of_dvd (ha.1.2.1 i).1 (Nat.prod_primeFactors_dvd _)).trans le)) lt

end
end PrimePairs

namespace PrimePairs
open OMA.S_oeis_a397128 ParallelPrimeRuns Finset Filter
noncomputable section
open scoped Classical

abbrev New (a : ℕ → ℕ) (i : ℕ) :=
  F (a i) \ F (a (i-1))

variable {a : ℕ → ℕ} {i p C : ℕ}

lemma outsider (ha : IsLexLeast a) (free : Unused a i p)
    {r : ℕ} (hr : r ∈ New a i) (rp : r ≠ p) :
    New a i ⊆ {p,r} := by
  intro q hq
  by_cases qp : q = p
  · exact mem_insert.mpr (.inl qp)
  have e := le_antisymm (trim ha free hq qp (mem_sdiff.mp hr).1 rp)
    (trim ha free hr rp (mem_sdiff.mp hq).1 qp)
  simp [e]

lemma few_new (ha : IsLexLeast a) (free : Unused a i p) :
    (New a i).card ≤ 2 := by
  by_cases h : ∃ r ∈ New a i, r ≠ p
  · obtain ⟨r,hr,rp⟩ := h
    exact (card_le_card (outsider ha free hr rp)).trans (by simp [Ne.symm rp])
  · push Not at h
    have sub : New a i ⊆ {p} := fun q hq => mem_singleton.mpr (h q hq)
    exact (card_le_card sub).trans (by simp)

lemma alone (ha : IsLexLeast a) (free : Unused a i p) (large : 2 < p)
    (now : 2 ∈ F (a i)) (old : 2 ∈ F (a (i-1))) (fresh : p ∉ F (a (i-1))) :
    New a i = {p} := by
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨free.1,fresh⟩))
  intro q hq
  rw [mem_singleton]
  by_contra ne
  have two := le_antisymm (trim ha free hq ne now large.ne)
    (Nat.prime_of_mem_primeFactors (mem_sdiff.mp hq).1).two_le
  exact (mem_sdiff.mp hq).2 (by rwa [two])

lemma new_at_next (ha : IsLexLeast a) (hi : 0 < i) :
    F (a (i+1)) ∩ F (a i) = New a i := by
  ext q
  rw [mem_inter]
  refine Iff.trans ?_ mem_sdiff.symm
  by_cases hm : q ∈ F (a i)
  · have hh := fit_actual ha (i+1) q (by simpa using hm) (by omega)
    rw [show i+1-2 = i-1 by omega,or_iff_right (by omega : i+1 ≠ 1)] at hh
    simp [hm,hh]
  · simp [hm]

lemma new_short (ha : IsLexLeast a) (hi : 0 < i)
    (free : Unused a i p) (bd : a (i+1) ≤ 8 * ∏ x ∈ New a i, x) :
    Short a (i+1) := by
  let W := New a i
  have sub : W ⊆ F (a (i+1)) := by
    rw [show W = F (a (i+1)) ∩ F (a i) from (new_at_next ha hi).symm]
    exact inter_subset_left
  have primes : ∀ q ∈ W, Nat.Prime q := fun q hq => Nat.prime_of_mem_primeFactors (sub hq)
  have prod : (∏ x ∈ W, x) ∣ a (i+1) :=
    (prod_dvd_prod_of_subset _ _ (fun x : ℕ => x) sub).trans (Nat.prod_primeFactors_dvd _)
  obtain ⟨m,he⟩ := prod
  have pos := (ha.1.2.1 (i+1)).1
  rw [he] at bd pos
  have le : m ≤ 8 := Nat.le_of_mul_le_mul_left (by rw [mul_comm 8] at bd; exact bd)
    (product_pos primes)
  refine ⟨W,by simp only [Nat.add_sub_cancel]; exact sdiff_subset, few_new ha free,?_⟩
  intro q hq hn
  have prime := Nat.prime_of_mem_primeFactors hq
  have dvd := Nat.dvd_of_mem_primeFactors hq
  rw [he] at dvd
  rcases prime.dvd_mul.mp dvd with h|h
  · have hh := Nat.mem_primeFactors.mpr ⟨prime,h,(product_pos primes).ne'⟩
    rw [Nat.primeFactors_prod primes] at hh
    exact (hn hh).elim
  · have := Nat.le_of_dvd (Nat.pos_of_mul_pos_left pos) h
    omega

end
end PrimePairs

namespace PrimePairs
open OMA.S_oeis_a397128 ParallelPrimeRuns Finset Filter
noncomputable section
open scoped Classical

variable {a : ℕ → ℕ} {i p C : ℕ} {W : Finset ℕ}

lemma partner_value (h : ∀ q ∈ W, Nat.Prime q) (hp : p ∈ W) (large : 2 < p)
    {k : ℕ} (hk : 2 ≤ k) :
    S (2^k * ∏ q ∈ W, q) ∧ F (2^k * ∏ q ∈ W, q) = insert 2 W := by
  have pos := product_pos h
  have pp := h p hp
  have pk : 0 < 2^k := by positivity
  have supp : F (2^k * ∏ q ∈ W, q) = insert 2 W := by
    rw [F,Nat.primeFactors_mul pk.ne' pos.ne',Nat.primeFactors_pow _ (by omega : k ≠ 0),
      Nat.prime_two.primeFactors,Nat.primeFactors_prod h]
    simp
  refine ⟨⟨Nat.mul_pos pk pos,?_,?_⟩,supp⟩
  · intro sf
    apply (Nat.squarefree_iff_prime_squarefree.mp sf) 2 Nat.prime_two
    rw [← sq]
    exact (pow_dvd_pow 2 hk).trans (dvd_mul_right _ _)
  · intro pow
    have split : p * (∏ q ∈ W.erase p, q) = ∏ q ∈ W, q :=
      mul_prod_erase _ (fun x : ℕ => x) hp
    have div := pow p pp ((mem_of_prime pp (Nat.mul_pos pk pos)).mp (by rw [supp]; simp [hp]))
    rw [sq,←split,mul_left_comm (2^k) p] at div
    have d := Nat.dvd_of_mul_dvd_mul_left pp.pos div
    rcases pp.dvd_mul.mp d with d|d
    · exact large.not_ge (Nat.le_of_dvd (by decide : 0 < 2) (pp.dvd_of_dvd_pow d))
    · have h' : ∀ q ∈ W.erase p, Nat.Prime q := fun q hq => h q (mem_of_mem_erase hq)
      have fp := Nat.mem_primeFactors.mpr ⟨pp,d,(product_pos h').ne'⟩
      rw [Nat.primeFactors_prod h'] at fp
      exact notMem_erase _ _ fp

lemma unused_of_first (hp : p ∈ F (a i)) (first : ∀ j < i, p ∉ F (a j)) :
    Unused a i p := by
  refine ⟨hp,?_⟩
  intro m _ h _ j hj eq
  exact first j hj (by rwa [eq])

/-- The term following a fresh prime must be small relative to the
product of its required primes, unless 2 is forbidden. -/
lemma low_return (ha : IsLexLeast a) (hi : 0 < i)
    (hp : p ∈ F (a i)) (large : 2 < p) (first : ∀ j < i, p ∉ F (a j))
    (ok : ¬ (2 ∈ F (a i) ∧ 2 ∈ F (a (i-1)))) :
    Short a (i+1) := by
  let W := New a i
  have hw : p ∈ W := mem_sdiff.mpr ⟨hp,first (i-1) (by omega)⟩
  have primes : ∀ q ∈ W, Nat.Prime q :=
    fun q hq => Nat.prime_of_mem_primeFactors (mem_sdiff.mp hq).1
  have fit : Fits a (i+1) (insert 2 W) := by
    apply fit_after hi
    refine Subset.antisymm ?_ ?_
    · intro q hq
      obtain ⟨hs,hq⟩ := mem_inter.mp hq
      rcases mem_insert.mp hs with eq|h
      · subst q; exact mem_sdiff.mpr ⟨hq,fun ht => ok ⟨hq,ht⟩⟩
      · exact h
    · intro q h
      exact mem_inter.mpr ⟨mem_insert_of_mem h,(mem_sdiff.mp h).1⟩
  have le (k : ℕ) (hk : 2 ≤ k) (other : a i ≠ 2^k * ∏ q ∈ W, q) :
      a (i+1) ≤ 2^k * ∏ q ∈ W, q := by
    obtain ⟨letter,supp⟩ := partner_value primes hw large hk
    refine greedy ha letter ?_ (by rw [supp]; exact fit)
    intro j hj eq
    by_cases h : j=i
    · exact other (h ▸ eq)
    · apply first j (by omega)
      rw [eq,supp]; simp [hw]
  apply new_short ha hi (unused_of_first hp first)
  by_cases eq : a i = 4 * ∏ q ∈ W, q
  · refine le 3 (by decide) ?_
    rw [eq]
    exact ne_of_lt (Nat.mul_lt_mul_of_pos_right (by decide : 4 < 2^3) (product_pos primes))
  · exact (le 2 (by decide) eq).trans (Nat.mul_le_mul_right _ (by decide : 2^2 ≤ 8))

end
end PrimePairs

namespace PrimePairs
open OMA.S_oeis_a397128 ParallelPrimeRuns Finset Filter
noncomputable section
open scoped Classical

variable {a : ℕ → ℕ} {i p C : ℕ}

/-- If 2 must be avoided on the second occurrence of p, then no earlier
compatible value was divisible by p. Only p can be inherited. -/
lemma high_pair (ha : IsLexLeast a) (hi : 0 < i)
    (hp : p ∈ F (a i)) (large : 2 < p) (first : ∀ j < i, p ∉ F (a j))
    (now : 2 ∈ F (a i)) (old : 2 ∈ F (a (i-1))) :
    ∃ r : ℕ, Nat.Prime r ∧ r ≠ p ∧ r ≠ 2 ∧ F (a (i+1)) = {p,r} ∧
      Fits a (i+2) {2,r} := by
  have fresh := first (i-1) (by omega)
  have he := alone ha (unused_of_first hp first) large now old fresh
  have hpi := twice ha hi hp fresh
  have free : Unused a (i+1) p := by
    refine ⟨hpi,?_⟩
    intro m _ hpm fit j hj ej
    by_cases h : j=i
    · subst j
      have ht := fit 2 (by simpa using now) (by omega)
      rw [← ej,show i+1-2 = i-1 by omega,or_iff_right (by omega : i+1 ≠ 1)] at ht
      exact ht.mp now old
    · exact first j (by omega) (by rwa [ej])
  have eq := (new_at_next ha hi).trans he
  have diff (q : ℕ) (hq : q ∈ F (a (i+1))) (qp : q ≠ p) : q ∈ New a (i+1) := by
    refine mem_sdiff.mpr ⟨hq,?_⟩
    rw [Nat.add_sub_cancel]
    intro h
    have hh := mem_inter.mpr ⟨hq,h⟩
    rw [eq] at hh
    exact qp (mem_singleton.mp hh)
  obtain ⟨r,hr,rp⟩ : ∃ r ∈ F (a (i+1)), r ≠ p := by
    by_contra! h
    have le : F (a (i+1)) ⊆ {p} := fun r hr => mem_singleton.mpr (h r hr)
    have h₁ := (card_le_card le).trans_eq (card_singleton p)
    have h₂ := (good (ha.1.2.1 (i+1))).1
    omega
  have rn := diff r hr rp
  have ro : r ∉ F (a i) := by simpa using (mem_sdiff.mp rn).2
  have supp : F (a (i+1)) = {p,r} := by
    refine Subset.antisymm ?_ (insert_subset hpi (singleton_subset_iff.mpr hr))
    intro q hq
    by_cases h : q=p
    · exact mem_insert.mpr (.inl h)
    · exact outsider ha free rn rp (diff _ hq h)
  refine ⟨r,Nat.prime_of_mem_primeFactors hr,rp,by rintro rfl; contradiction,supp,?_⟩
  apply fit_after (by omega : 0 < i+1)
  rw [Nat.add_sub_cancel,supp]
  ext q
  refine Iff.trans ?_ mem_sdiff.symm
  by_cases h : q=p
  · subst q; simp [hp,large.ne',Ne.symm rp]
  by_cases k : q=r
  · subst q; simp [ro]
  simp [h,k]

/-- At every such large-prime debut the second prime r is bounded:
otherwise 4r was used, or is an immediate candidate. -/
lemma bounded_r (ha : IsLexLeast a) (bd : ∀ i, Short a i → a i ≤ C)
    {r : ℕ} (hr : Nat.Prime r) (supp : F (a (i+1)) = {p,r})
    (fit : Fits a (i+2) {2,r}) : r ≤ C + a 0 + 27 := by
  by_contra! h
  have hs : S (4*r) := prime_power_label hr Nat.prime_two (by decide : 2 ≤ 2) (by omega)
  have he : F (4*r) = {2,r} := shape hr Nat.prime_two (by decide : 2 ≠ 0)
  rw [← he] at fit
  have le : a (i+2) ≤ 4*r := by
    apply greedy ha hs _ fit
    intro j _ hj
    have := four_nine ha bd hr (by omega) (by omega) ⟨j,Or.inl hj⟩
    omega
  have mem : r ∈ F (a (i+2)) :=
    (fits_of_agree ha (i:=i+2) (T:=F (a (i+2))) (fun _ _ => Iff.rfl) r
      (by rw [show i+2-1=i+1 by omega,supp]; simp) (by omega)).mpr
      ((fit r (by rw [show i+2-1=i+1 by omega,supp]; simp) (by omega)).mp (by rw [he]; simp))
  have := short_bounds ha bd mem (by rw [show i+2-1=i+1 by omega,supp]; simp) (by omega)
  omega

end
end PrimePairs

namespace PrimePairs
open OMA.S_oeis_a397128 ParallelPrimeRuns Finset Filter
noncomputable section
open scoped Classical

variable {a : ℕ → ℕ} {X : Finset ℕ}

theorem not_all (ha : IsLexLeast a) : ¬AllMissing a := by
  intro bad
  obtain ⟨C,bd⟩ := bounded_short ha bad
  obtain ⟨N,hN⟩ := eventually_atTop.1 (forbid_bounded ha (range (C+a 0+28)))
  obtain ⟨i,p,hi,hp,hpi,first⟩ := big_debut ha bad ((range N).sup a+C+27)
  have large : 2 < p := by omega
  have le : N ≤ i := by
    by_contra! h
    have q : a i ≤ (range N).sup a := le_sup (mem_range.mpr h)
    have := Nat.le_of_dvd (ha.1.2.1 i).1 (Nat.dvd_of_mem_primeFactors hpi)
    omega
  by_cases two : 2 ∈ F (a i) ∧ 2 ∈ F (a (i-1))
  · obtain ⟨r,hr,rp,ne,supp,fit⟩ := high_pair ha hi hpi large first two.1 two.2
    have rb := bounded_r ha bd hr supp fit
    have sub : ({2,r} : Finset ℕ) ⊆ range (C+a 0+28) := by
      intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rw [mem_range]
      omega
    have feas : Feasible {2,r} := by
      refine ⟨by simp [Ne.symm ne],?_⟩
      intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl
      · exact Nat.prime_two
      · assumption
    exact hN (i+2) (by omega) _ sub (bad _ feas) fit
  · have s := low_return ha hi hpi large first two
    have hp2 := twice ha hi hpi (first (i-1) (by omega))
    have le2 := Nat.le_of_dvd (ha.1.2.1 (i+1)).1 (Nat.dvd_of_mem_primeFactors hp2)
    have := bd (i+1) s
    omega

theorem no_pair (ha : IsLexLeast a) (hx : Feasible X) : ¬Shatters a X :=
  fun h => not_all ha (fun _ ht => amplify ha hx h ht)

end
end PrimePairs

theorem OMA.solution : OMA.R_oeis_a397128_R2_H2_R1.H1 := by
  intro a ha V vc vp allTraces
  apply PrimePairs.no_pair ha (X:=V) ⟨vc,vp⟩
  intro B hB
  obtain ⟨m,hm,om,eq⟩ := allTraces B hB
  exact ⟨m.primeFactors,⟨m,hm,rfl,om⟩,eq⟩
