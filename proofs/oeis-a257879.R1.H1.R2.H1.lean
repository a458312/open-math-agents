import OMAReductions.R_oeis_a257879_R1_H1_R2

-- Credit: @a458312
-- The rule invariants are from the parent reduction by @perturbedmuffin.
-- Qualitative negative coverage: @JJYYY-JJY in the A257876 LTS notes.
-- Matching and bounds: @Cameron-Lyons, @sunidhiashtekar and @PythonProgrammer77.

namespace KWalk
open OMA.S_oeis_a257879 OMA.R_oeis_a257879_R1

-- The next indexing and bound lemmas are adapted from @Qwert-ly.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ddeb059479a9d851a93e61fac0026524ba06192a/reductions/oeis-a257879.R1.H1.R1.lean#L25-L169 (via LTS Wiki)
noncomputable def xTerm (a1 : ℕ) (d1 : ℤ) (i : ℕ) : ℕ :=
  (state a1 d1 i).1.getD 0 0

variable (a : ℕ) (d : ℤ)

lemma xTerm_eq_aSeq (i : ℕ) : aSeq a d (i + 1) = xTerm a d i := by
  have hl := (inv a d i).2.2.1
  change (state a d (i + 1)).1.reverse.getD i 0 = (state a d i).1.getD 0 0
  rw [fst_getD_le a d i (i + 1) i (by omega) (by omega),
    List.getD_eq_getElem _ _ (by rw [List.length_reverse, hl]; omega),
    List.getElem_reverse, List.getD_eq_getElem _ _ (by omega)]
  apply getElem_congr_idx
  omega

lemma xTerm_inj : Function.Injective (xTerm a d) := by
  intro i j h
  rw [← xTerm_eq_aSeq, ← xTerm_eq_aSeq] at h
  exact Nat.succ.inj (a_inj a d (show 1 ≤ i + 1 by omega) (show 1 ≤ j + 1 by omega) h)

lemma step_lists (A : List ℕ) (D : List ℤ) :
    let z := (step (A, D)).1.getD 0 0
    step (A, D) = (z :: A, ((z : ℤ) - A.getD 0 0) :: D) := by
  unfold step
  simp only
  split
  · rfl
  · simp [List.getD]

lemma state_mem_iff (t v : ℕ) (e : ℤ) :
    (v ∈ (state a d t).1 ↔ ∃ j ≤ t, xTerm a d j = v) ∧
    (e ∈ (state a d t).2 ↔ e = d ∨ ∃ j < t,
      (xTerm a d (j + 1) : ℤ) - xTerm a d j = e) := by
  induction t with
  | zero => simp [state, xTerm, List.getD, eq_comm]
  | succ t ih =>
    have hs : state a d (t + 1) =
        (xTerm a d (t + 1) :: (state a d t).1,
          ((xTerm a d (t + 1) : ℤ) - xTerm a d t) :: (state a d t).2) :=
      step_lists (state a d t).1 (state a d t).2
    rw [hs]
    simp only [List.mem_cons, ih.1, ih.2]
    constructor
    · constructor
      · rintro (h | ⟨j, hj, h⟩)
        · exact ⟨t + 1, le_rfl, h.symm⟩
        · exact ⟨j, by omega, h⟩
      · rintro ⟨j, hj, h⟩
        by_cases he : j = t + 1
        · subst j; exact Or.inl h.symm
        · exact Or.inr ⟨j, by omega, h⟩
    · constructor
      · rintro (h | h | ⟨j, hj, h⟩)
        · exact Or.inr ⟨t, by omega, h.symm⟩
        · exact Or.inl h
        · exact Or.inr ⟨j, by omega, h⟩
      · rintro (h | ⟨j, hj, h⟩)
        · exact Or.inr (Or.inl h)
        by_cases he : j = t
        · subst j; exact Or.inl h.symm
        · exact Or.inr (Or.inr ⟨j, by omega, h⟩)

-- On an ascent both searches block every smaller positive target other than the source.
lemma step_props (A : List ℕ) (D : List ℤ)
    (hneStep : (step (A, D)).1.getD 0 0 ≠ A.getD 0 0) :
    let y := A.getD 0 0
    let z := (step (A, D)).1.getD 0 0
    (z < y ∧ 1 ≤ z ∧ (z : ℤ) - y ∉ D) ∨
    (y < z ∧ ∀ v : ℕ, 1 ≤ v → v < z → v ≠ y → v ∈ A ∨ (v : ℤ) - y ∈ D) := by
  unfold step
  simp only
  set y := A.getD 0 0
  set g := Nat.findGreatest (fun v => 1 ≤ v ∧ ((v : ℤ) - y) ∉ D ∧ v ∉ A) (y - 1) with hg
  by_cases h : g ≠ 0
  · rw [if_pos h]
    have hp := Nat.findGreatest_of_ne_zero hg.symm h
    have hl : g ≤ y - 1 := Nat.findGreatest_le (y - 1)
    exact Or.inl ⟨show g < y by omega, hp.1, hp.2.1⟩
  rw [if_neg h]
  let S := {u : ℕ | 0 < u ∧ (u : ℤ) ∉ D ∧ y + u ∉ A}
  have hzy : y + sInf S ≠ y := by
    change (if g ≠ 0 then (g :: A, ((g : ℤ) - y) :: D)
      else ((y + sInf S) :: A, ((sInf S : ℕ) : ℤ) :: D)).1.getD 0 0 ≠ y at hneStep
    rw [if_neg h] at hneStep
    exact hneStep
  refine Or.inr ⟨show y < y + sInf S by omega, ?_⟩
  intro v hv hvz hne
  change v < y + sInf S at hvz
  by_contra! hf
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hz : g = 0 := by omega
    rw [hg] at hz
    exact Nat.findGreatest_eq_zero_iff.mp hz hv (by omega) ⟨hv, hf.2, hf.1⟩
  · have hm : v - y ∈ S := by
      refine ⟨by omega, ?_, ?_⟩
      · rw [Nat.cast_sub hgt.le]; exact hf.2
      · rw [Nat.add_sub_of_le hgt.le]; exact hf.1
    have := Nat.sInf_le hm
    omega

lemma blocked (i v : ℕ) (hu : ¬ xTerm a d (i + 1) < xTerm a d i)
    (hv : 1 ≤ v) (hz : v < xTerm a d (i + 1)) :
    v ∈ (state a d i).1 ∨ (v : ℤ) - xTerm a d i ∈ (state a d i).2 := by
  by_cases he : v = xTerm a d i
  · exact Or.inl ((state_mem_iff a d i v d).1.mpr ⟨i, le_rfl, he.symm⟩)
  have hne : xTerm a d (i + 1) ≠ xTerm a d i :=
    fun h => (show i + 1 ≠ i by omega) (xTerm_inj a d h)
  rcases step_props (state a d i).1 (state a d i).2 hne with hd | hs
  · exact (hu hd.1).elim
  · exact hs.2 v hv hz he

lemma linear_bound (i : ℕ) : xTerm a d i ≤ max a (2 * i + 1) := by
  induction i with
  | zero => exact le_max_left a _
  | succ i ih =>
    by_cases hd : xTerm a d (i + 1) < xTerm a d i
    · omega
    let A := (state a d i).1.toFinset
    let D := (state a d i).2.toFinset
    let f := fun e : ℤ => (e + xTerm a d i).toNat
    have sub : Finset.range (xTerm a d (i + 1)) ⊆ insert 0 (A ∪ D.image f) := by
      intro v hv
      by_cases h : v = 0
      · exact Finset.mem_insert.mpr (Or.inl h)
      refine Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr ?_))
      rcases blocked a d i v hd (by omega) (Finset.mem_range.mp hv) with ha | he
      · exact Or.inl (List.mem_toFinset.mpr ha)
      · exact Or.inr (Finset.mem_image.mpr
          ⟨(v : ℤ) - xTerm a d i, List.mem_toFinset.mpr he, by simp [f]⟩)
    have hc := Finset.card_le_card sub
    rw [Finset.card_range] at hc
    have hA : A.card = i + 1 :=
      (List.toFinset_card_of_nodup (inv a d i).1).trans (inv a d i).2.2.1
    have hD : D.card = i + 1 :=
      (List.toFinset_card_of_nodup (inv a d i).2.1).trans (inv a d i).2.2.2.1
    have hi : (D.image f).card ≤ D.card := Finset.card_image_le
    have hu := Finset.card_union_le A (D.image f)
    have hz := Finset.card_insert_le 0 (A ∪ D.image f)
    omega

end KWalk

namespace KWalk
open OMA.S_oeis_a257879 OMA.R_oeis_a257879_R1 Finset Filter
noncomputable section
open scoped Classical
variable {x : ℕ → ℕ} {d : ℤ}

/-! ## Rule invariants and displacement estimates -/

def delta (x : ℕ → ℕ) (i : ℕ) : ℤ := (x (i+1) : ℤ) - x i

structure Rule (x : ℕ → ℕ) (d : ℤ) : Prop where
  inj : Function.Injective x
  dif : Function.Injective (delta x)
  seed : ∀ i, delta x i ≠ d
  bound : ∀ i, x i ≤ max (x 0) (2 * i + 1)
  block : ∀ i v : ℕ, 1 ≤ v →
    ((x i < x (i+1) ∧ v < x (i+1)) ∨ (x (i+1) < v ∧ v < x i)) →
    (∃ j ≤ i, x j = v) ∨ (v : ℤ) - x i = d ∨ ∃ j < i, delta x j = (v : ℤ) - x i

lemma lowerBlocked (A : List ℕ) (D : List ℤ) (v : ℕ)
    (hv : 1 ≤ v) (hz : (step (A, D)).1.getD 0 0 < v) (hu : v < A.getD 0 0) :
    v ∈ A ∨ (v : ℤ) - A.getD 0 0 ∈ D := by
  by_contra! h
  let y := A.getD 0 0
  let P := fun u : ℕ => 1 ≤ u ∧ (u : ℤ) - y ∉ D ∧ u ∉ A
  have hp : P v := ⟨hv, h.2, h.1⟩
  have hy : v < y := hu
  have hl : v ≤ Nat.findGreatest P (y-1) := Nat.le_findGreatest (by omega) hp
  have hn : Nat.findGreatest P (y-1) ≠ 0 := by omega
  unfold step at hz
  simp only at hz
  rw [if_pos hn] at hz
  exact (not_lt.mpr hl) hz

lemma freshDelta (a : ℕ) (d : ℤ) (i : ℕ) :
    delta (xTerm a d) i ∉ (state a d i).2 := by
  have hs : state a d (i + 1) =
      (xTerm a d (i + 1) :: (state a d i).1,
        delta (xTerm a d) i :: (state a d i).2) :=
    step_lists (state a d i).1 (state a d i).2
  have hd := (inv a d (i + 1)).2.1
  rw [hs] at hd
  exact (List.nodup_cons.mp hd).1

lemma rule (a : ℕ) (d : ℤ) : Rule (xTerm a d) d := by
  have hf (i : ℕ) := mt (state_mem_iff a d i 0 (delta (xTerm a d) i)).2.mpr
    (freshDelta a d i)
  refine ⟨xTerm_inj a d, ?_, fun i e => hf i (.inl e), linear_bound a d, ?_⟩
  · intro i j h
    rcases lt_trichotomy i j with hl|he|hg
    · exact (hf j (.inr ⟨i, hl, h⟩)).elim
    · exact he
    · exact (hf i (.inr ⟨j, hg, h.symm⟩)).elim
  · intro i v hv hm
    let e := (v : ℤ) - xTerm a d i
    apply Or.imp (state_mem_iff a d i v e).1.mp (state_mem_iff a d i v e).2.mp
    rcases hm with ⟨hu, hz⟩|⟨hz, hu⟩
    · exact blocked a d i v (by omega) hv hz
    · exact lowerBlocked (state a d i).1 (state a d i).2 v hv hz hu

def rises (x : ℕ → ℕ) (n : ℕ) := (range n).filter (fun i => x i < x (i+1))
def falls (x : ℕ → ℕ) (n : ℕ) := (range n).filter (fun i => x (i+1) < x i)
def upLen (x : ℕ → ℕ) (i : ℕ) : ℕ := x (i+1) - x i
def dnLen (x : ℕ → ℕ) (i : ℕ) : ℕ := x i - x (i+1)

lemma mem_rises {i n : ℕ} : i ∈ rises x n ↔ i < n ∧ x i < x (i+1) := by
  simp [rises]
lemma mem_falls {i n : ℕ} : i ∈ falls x n ↔ i < n ∧ x (i+1) < x i := by
  simp [falls]

lemma counts (w : Rule x d) (n : ℕ) : (rises x n).card + (falls x n).card = n := by
  have he : falls x n = (range n).filter (fun i => ¬ x i < x (i+1)) := by
    ext i
    have hn : x i ≠ x (i+1) := w.inj.ne (by omega)
    rw [mem_falls, mem_filter, mem_range]
    omega
  unfold rises
  rw [he, card_filter_add_card_filter_not, card_range]

lemma injUp (w : Rule x d) (n : ℕ) : Set.InjOn (upLen x) (rises x n) := by
  intro i hi j hj he
  have := (mem_rises.mp hi).2
  have := (mem_rises.mp hj).2
  apply w.dif
  unfold upLen at he
  unfold delta
  omega

lemma injDn (w : Rule x d) (n : ℕ) : Set.InjOn (dnLen x) (falls x n) := by
  intro i hi j hj he
  have := (mem_falls.mp hi).2
  have := (mem_falls.mp hj).2
  apply w.dif
  unfold dnLen at he
  unfold delta
  omega

lemma distances (x : ℕ → ℕ) (n : ℕ) :
    (∑ i ∈ falls x n, dnLen x i) + x n = x 0 + ∑ i ∈ rises x n, upLen x i := by
  unfold falls rises
  rw [sum_filter, sum_filter]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ]
    unfold upLen dnLen at *
    split_ifs <;> omega

lemma minSum (s : Finset ℕ) (hp : ∀ i ∈ s, 0 < i) :
    s.card * (s.card+1) ≤ 2 * ∑ i ∈ s, i := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hn : s.Nonempty
    · let m := s.max' hn
      have hm : m ∈ s := s.max'_mem hn
      have hc : s.card ≤ m := by
        have hsub : s ⊆ Icc 1 m := fun i hi => mem_Icc.mpr ⟨hp i hi, s.le_max' i hi⟩
        simpa using card_le_card hsub
      have hh := ih (s.erase m) (erase_ssubset hm) (fun i hi => hp i (mem_of_mem_erase hi))
      have hs := sum_erase_add _ (fun i : ℕ => i) hm
      have h := card_erase_add_one hm
      nlinarith
    · simp [not_nonempty_iff_eq_empty.mp hn]

lemma minDown (w : Rule x d) (n : ℕ) :
    (falls x n).card * ((falls x n).card + 1) ≤
      2 * ∑ i ∈ falls x n, dnLen x i := by
  have h := minSum ((falls x n).image (dnLen x)) (by
    intro m hm
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hm
    exact Nat.sub_pos_of_lt (mem_falls.mp hi).2)
  rw [card_image_of_injOn (injDn w n), sum_image (injDn w n)] at h
  exact h

def used (x : ℕ → ℕ) (d : ℤ) (n : ℕ) (e : ℤ) : Prop :=
  e = d ∨ ∃ i < n, delta x i = e

lemma usedMono {m n : ℕ} {e : ℤ} (hmn : m ≤ n) (h : used x d m e) : used x d n e := by
  rcases h with he|⟨j, hj, he⟩
  · exact Or.inl he
  · exact Or.inr ⟨j, by omega, he⟩

def sources (x : ℕ → ℕ) (n b : ℕ) :=
  (range n).filter (fun j => delta x j = -(b : ℤ))

lemma oneSource (w : Rule x d) (n b : ℕ) : (sources x n b).card ≤ 1 := by
  refine card_le_one.mpr ?_
  intro i hi j hj
  exact w.dif ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)

lemma priorOfNoShort (w : Rule x d) {n h : ℕ}
    (hh : 1 ≤ h) (ha : ¬used x d n (-(h : ℤ))) {i : ℕ} (hs : ∀ k : ℕ, 0 < k → k < h → delta x i ≠ -(k : ℤ)) (hin : i < n)
    (hx : h < x i) : ∃ j < i, x j + h = x i := by
  have hn : x i ≠ x (i+1) := w.inj.ne (by omega)
  let v := x i - h
  have hv : 1 ≤ v := by unfold v; omega
  have he : (v : ℤ) - x i = -(h : ℤ) := by unfold v; omega
  have hvx : v < x i := by unfold v; omega
  have hb : (x i < x (i+1) ∧ v < x (i+1)) ∨ (x (i+1) < v ∧ v < x i) := by
    by_contra! hbad
    have hfall : x (i+1) < x i := by omega
    let k := x i - x (i+1)
    have hk : 0 < k := by unfold k; omega
    have hkh : k ≤ h := by unfold k v at *; omega
    have ed : delta x i = -(k : ℤ) := by unfold delta k; omega
    rcases hkh.eq_or_lt with heq|hlt
    · exact ha (.inr ⟨i, hin, by rw [heq] at ed; exact ed⟩)
    exact hs k hk hlt ed
  rcases w.block i v hv hb with ⟨j, hj, ej⟩|hd|⟨j, hj, ej⟩
  · have hjne : j ≠ i := by intro hji; subst j; omega
    exact ⟨j, by omega, by unfold v at ej; omega⟩
  · exact (ha (.inl (he.symm.trans hd))).elim
  · exact (ha (.inr ⟨j, by omega, ej.trans he⟩)).elim

def marked (x : ℕ → ℕ) (n : ℕ) (E : Finset ℕ) := (range n).filter (fun i => x i ∈ E)

lemma cardMarked (w : Rule x d) (n : ℕ) (E : Finset ℕ) : (marked x n E).card ≤ E.card := by
  have h : (marked x n E).image x ⊆ E := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
    exact (mem_filter.mp hi).2
  simpa [card_image_of_injective _ w.inj] using card_le_card h

lemma excessSum (w : Rule x d) {n K : ℕ} (T : Finset ℕ)
    (ht : T ⊆ rises x n) (hu : ∀ i ∈ T, upLen x i < K) :
    2 * ∑ i ∈ T, upLen x i ≤ K*K := by
  have hsub : T.image (upLen x) ⊆ range K := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
    exact mem_range.mpr (hu i hi)
  have he := sum_le_sum_of_subset_of_nonneg (f := fun i : ℕ => i) hsub
    (by intro i _ _; omega)
  rw [sum_image ((injUp w n).mono (by intro i hi; exact ht hi))] at he
  rw [mul_comm]
  exact (Nat.mul_le_mul_right 2 he).trans (by
    rw [sum_range_id_mul_two]
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _))

lemma countBudget {n p q a K E : ℕ} (hc : p+q=n) (hp : p ≤ K+E)
    (hq : q*(q+1) ≤ 2*a + K*K + 2*E*(2*n+1+a)) :
    n ≤ 2*K + 6*E + 2*a + 2 := by
  by_contra! h
  have hn : (2*K + 6*E + 2*a + 3)*n ≤ n*n := Nat.mul_le_mul_right _ h
  have hl : q + K + E ≥ n := by omega
  have hg : (n - (K+E))^2 ≤ q^2 := Nat.pow_le_pow_left (by omega) _
  have hw : (n - (K+E) + (K+E))^2 = n^2 := by rw [Nat.sub_add_cancel (by omega)]
  have he := Nat.mul_le_mul_right (2*a+2) (show E+1 ≤ n by omega)
  have hi := Nat.mul_le_mul_right (K+E) (Nat.sub_le n (K+E))
  nlinarith [congrArg (fun v => v*(K+E)) (Nat.sub_add_cancel (show K+E ≤ n by omega))]

lemma compactBound (w : Rule x d) {n K : ℕ} (E : Finset ℕ)
    (bound : ∀ i < n, x i ∉ E → upLen x i < K) :
    n ≤ 2*K + 6*E.card + 2*x 0 + 2 := by
  let R := rises x n
  let T := R.filter (fun i => x i ∉ E)
  let S := R.filter (fun i => x i ∈ E)
  have hs : S ⊆ marked x n E := by
    intro i hi
    have hh := mem_filter.mp hi
    exact mem_filter.mpr ⟨(mem_filter.mp hh.1).1, hh.2⟩
  have hcs := (card_le_card hs).trans (cardMarked w n E)
  have ht : T ⊆ rises x n := filter_subset _ _
  have hu : ∀ i ∈ T, upLen x i < K := by
    intro i hi
    obtain ⟨hr, hm⟩ := mem_filter.mp hi
    exact bound i (mem_rises.mp hr).1 hm
  have ts : S.card + T.card = (rises x n).card :=
    card_filter_add_card_filter_not (s := R) (fun i => x i ∈ E)
  have hct : T.card ≤ K := by
    have sub : T.image (upLen x) ⊆ range K := by
      intro v hv
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
      exact mem_range.mpr (hu i hi)
    have hc := card_le_card sub
    rw [card_range, card_image_of_injOn ((injUp w n).mono (by intro i hi; exact ht hi))] at hc
    exact hc
  refine countBudget (counts w n) (by omega) ?_
  have hsum : (∑ i ∈ S, upLen x i) + (∑ i ∈ T, upLen x i) =
      ∑ i ∈ rises x n, upLen x i := sum_filter_add_sum_filter_not R _ _
  have huS : ∑ i ∈ S, upLen x i ≤ E.card*(2*n+1+x 0) := by
    refine le_trans (sum_le_sum (g := fun _ => 2*n+1+x 0) ?_) ?_
    · intro i hi
      have := (mem_rises.mp (mem_filter.mp hi).1).1
      have := w.bound (i+1)
      unfold upLen
      omega
    · simpa using Nat.mul_le_mul_right (2*n+1+x 0) hcs
  have hd := minDown w n
  have he := distances x n
  have huT := excessSum w T ht hu
  nlinarith

/-! ## Short representations by missing lengths -/

lemma modRepresent {g b r : ℕ} (hg : 0 < g) (hr : Nat.gcd g b ∣ r) :
    ∃ k < g, k*b ≡ r [MOD g] := by
  let f := Nat.gcd g b
  let s := g/f
  have hf : 0 < f := Nat.gcd_pos_of_pos_left b hg
  have hfg : f ∣ g := Nat.gcd_dvd_left g b
  have hfb : f ∣ b := Nat.gcd_dvd_right g b
  have hs : s*f = g := Nat.div_mul_cancel hfg
  have sub (v : ℕ) (hv : f ∣ v) : v % g ∈ (range s).image (fun t => t*f) := by
    have hv' : f ∣ v % g := (Nat.mod_modEq v g).dvd_iff hfg |>.mpr hv
    have he := Nat.div_mul_cancel hv'
    have hlt : v % g / f < s := by
      apply lt_of_mul_lt_mul_right _ (Nat.zero_le f)
      rw [he, hs]
      exact Nat.mod_lt v hg
    exact mem_image.mpr ⟨_, mem_range.mpr hlt, he⟩
  let phi := fun k : ℕ => k*b % g
  have hinj : Set.InjOn phi (range s) := by
    intro i hi j hj he
    have heq : i ≡ j [MOD s] :=
      Nat.ModEq.cancel_right_div_gcd hg (show i*b ≡ j*b [MOD g] from he)
    exact (Nat.mod_eq_of_lt (mem_range.mp hi)).symm.trans
      (Eq.trans heq (Nat.mod_eq_of_lt (mem_range.mp hj)))
  have hsub : (range s).image phi ⊆ (range s).image (fun t => t*f) := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := mem_image.mp hv
    exact sub _ (dvd_mul_of_dvd_right hfb i)
  have heq := eq_of_subset_of_card_le hsub (by
    rw [card_image_of_injOn hinj]
    exact card_image_le)
  have hm := sub r hr
  rw [← heq] at hm
  obtain ⟨k, hk, ek⟩ := mem_image.mp hm
  exact ⟨k, (mem_range.mp hk).trans_le (Nat.div_le_self _ _), ek⟩

/-- Sums of magnitudes of omitted negative differences, each at most h. -/
inductive Reach (x : ℕ → ℕ) (d : ℤ) (n h : ℕ) : ℕ → Prop
  | zero : Reach x d n h 0
  | step {l b : ℕ} : Reach x d n h l → 0 < b → b ≤ h → ¬used x d n (-(b : ℤ)) →
      Reach x d n h (l+b)

lemma Reach.beforeTime {n h l m : ℕ} (hl : Reach x d n h l) (hm : m ≤ n) : Reach x d m h l := by
  induction hl with
  | zero => exact .zero
  | step _ hb hbh ha ih => exact .step ih hb hbh (fun he => ha (usedMono hm he))

lemma Reach.repeatStep {n h b l : ℕ} (hl : Reach x d n h l) (hb : 0 < b) (hbh : b ≤ h)
    (ha : ¬used x d n (-(b : ℤ))) (k : ℕ) : Reach x d n h (l + k*b) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [Nat.succ_mul, ← add_assoc]
    exact .step ih hb hbh ha

/-- The omitted lengths generate every multiple of g modulo h, with short witnesses. -/
def Spans (x : ℕ → ℕ) (d : ℤ) (n h g : ℕ) :=
  ∀ r : ℕ, g ∣ r → ∃ l ≤ 2*h*(h-g), l ≡ r [MOD h] ∧ Reach x d n h l

lemma selfSpans (x : ℕ → ℕ) (d : ℤ) (n h : ℕ) : Spans x d n h h :=
  fun _ hr => ⟨0, Nat.zero_le _, hr.zero_modEq_nat, .zero⟩

lemma double_le_of_dvd_ne {g f : ℕ} (hg : 0 < g) (hf : f ∣ g) (hne : f ≠ g) : 2*f ≤ g := by
  obtain ⟨u, hu⟩ := hf
  have hu' : 2 ≤ u := by
    by_contra! h
    interval_cases u <;> simp_all
  rw [hu, mul_comm 2 f]
  exact Nat.mul_le_mul_left f hu'

lemma spansGrow {m n h g b : ℕ} (hg : 0 < g) (hd : g ∣ h) (he : Spans x d n h g)
    (hm : m ≤ n) (hb : 0 < b) (hl : b < h) (hb' : ¬ g ∣ b) (ha : ¬used x d m (-(b : ℤ))) :
    Spans x d m h (Nat.gcd g b) := by
  intro r hr
  obtain ⟨k, hk, hkr⟩ := modRepresent hg hr
  have hgh := Nat.le_of_dvd (show 0 < h by omega) hd
  have hkb : k*b ≤ g*h := Nat.mul_le_mul hk.le hl.le
  let t := r + g*h - k*b
  have ht : g ∣ t := by
    apply Nat.ModEq.dvd'
    exact hkr.trans (Nat.modEq_add_modulus_mul_iff.mpr (Nat.ModEq.refl _))
  obtain ⟨l, hl', hmr, hreach⟩ := he t ht
  have hdiv := Nat.gcd_dvd_left g b
  have hsmall := double_le_of_dvd_ne hg hdiv (by
    intro eq
    exact hb' (eq ▸ Nat.gcd_dvd_right g b))
  have hs : 2*h*(h-g) + g*h ≤ 2*h*(h-Nat.gcd g b) := by
    nlinarith only [Nat.mul_le_mul_left h (show 2*(h-g)+g ≤ 2*(h-Nat.gcd g b) by omega)]
  refine ⟨l + k*b, by omega, ?_, (hreach.beforeTime hm).repeatStep hb hl.le ha k⟩
  have hr' := hmr.add_right (k*b)
  have htt : t+k*b = r+g*h := by unfold t; omega
  rw [htt] at hr'
  exact hr'.trans (Nat.add_mul_modulus_modEq_iff.mpr (Nat.ModEq.refl _))

lemma spansLarge {n h g l : ℕ} (he : Spans x d n h g) (ha : ¬used x d n (-(h : ℤ)))
    (hh : 0 < h) (hl : 2*h*h ≤ l) (hd : g ∣ l) : Reach x d n h l := by
  obtain ⟨r, hr, hm, hw⟩ := he l hd
  have hr' : r ≤ l := hr.trans ((Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans hl)
  obtain ⟨k, hk⟩ := hm.dvd'
  have eq : r + k*h = l := by rw [mul_comm k, ← hk]; omega
  exact eq ▸ hw.repeatStep hh le_rfl ha k

/-! ## Obstructions on the intermediate residue classes -/

def stops (x : ℕ → ℕ) (n h : ℕ) :=
  (Ico 1 h).biUnion (fun b => (sources x n b).image x)

lemma mem_stops {i n h b : ℕ} (hi : i < n) (hb : 0 < b) (hbh : b < h)
    (he : delta x i = -(b : ℤ)) : x i ∈ stops x n h :=
  mem_biUnion.mpr ⟨b, mem_Ico.mpr ⟨hb, hbh⟩,
    mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_range.mpr hi, he⟩, rfl⟩⟩

lemma stopsCard (w : Rule x d) (n h : ℕ) : (stops x n h).card ≤ h := by
  refine le_trans card_biUnion_le ?_
  refine le_trans (sum_le_sum (g := fun _ => 1) (fun b _ =>
      card_image_le.trans (oneSource w n b))) ?_
  simp

/-- Reverse a path of omitted lengths, provided all its vertices are away from
origins of shorter descents. -/
lemma follow (w : Rule x d) {n h l : ℕ} (p : Reach x d n h l)
    {j : ℕ} (hj : j < n) (hl : l < x j)
    (hs : ∀ v ∈ stops x n h, x j < v+l → v ≤ x j → False) :
    ∃ i ≤ j, x i + l = x j ∧ (0 < l → i < j) := by
  induction p generalizing j with
  | zero => exact ⟨j, le_rfl, by simp⟩
  | @step l b _ hb hbh ha ih =>
    have hn : ∀ k : ℕ, 0 < k → k < b → delta x j ≠ -(k : ℤ) := by
      intro k hk hlt he
      exact hs _ (mem_stops hj hk (hlt.trans_le hbh) he) (by omega) le_rfl
    obtain ⟨r, hr, er⟩ := priorOfNoShort w hb ha hn hj (by omega)
    obtain ⟨i, hi, ei, _⟩ := ih (j:=r) (by omega) (by omega)
      (by intro v hv h1 h2; exact hs v hv (by omega) (by omega))
    exact ⟨i, by omega, by omega, by omega⟩

lemma followMultiple (w : Rule x d) {n h : ℕ}
    (hh : 0 < h) (ha : ¬used x d n (-(h : ℤ)))
    (z k : ℕ) (hz : 0 < z) {j : ℕ} (hj : j < n) (he : x j = z+k*h)
    (hs : ∀ v ∈ stops x n h, z < v → v ≡ z [MOD h] → False) :
    ∃ i ≤ j, x i = z := by
  induction k generalizing j with
  | zero => exact ⟨j, le_rfl, by simpa using he⟩
  | succ k ih =>
    have hm : x j ≡ z [MOD h] := by
      rw [he]
      exact Nat.add_mul_modulus_modEq_iff.mpr (Nat.ModEq.refl _)
    rw [Nat.succ_mul] at he
    have hn : ∀ b : ℕ, 0 < b → b < h → delta x j ≠ -(b : ℤ) := by
      intro b hb hlt ed
      exact hs _ (mem_stops hj hb hlt ed) (by omega) hm
    obtain ⟨r, hr, er⟩ := priorOfNoShort w hh ha hn hj (by omega)
    obtain ⟨i, hi, ei⟩ := ih (j:=r) (by omega) (by omega)
    exact ⟨i, by omega, ei⟩

def near (B : Finset ℕ) (W : ℕ) :=
  insert 0 (B.biUnion (fun z => Icc (z-W) (z+W)))

lemma nearCard (B : Finset ℕ) (W : ℕ) : (near B W).card ≤ B.card*(2*W+1)+1 := by
  refine le_trans (card_insert_le _ _) (Nat.add_le_add_right
    (le_trans card_biUnion_le ?_) _)
  refine le_trans (sum_le_sum (g := fun _ => 2*W+1) ?_) ?_
  · intro z _
    rw [Nat.card_Icc]
    omega
  · simp

lemma far {B : Finset ℕ} {W u v : ℕ} (hu : u ∉ near B W)
    (hv : v ∈ B) (h1 : u ≤ v+W) (h2 : v ≤ u+W) : False :=
  hu (mem_insert.mpr (.inr (mem_biUnion.mpr ⟨v,hv,mem_Icc.mpr ⟨by omega,h1⟩⟩)))

lemma middleDivision {h g u W : ℕ} (hh : 0 < h) (hg : g ∣ h)
    (hgW : g ∣ W) (hgu : g ∣ u) (hu : W ≤ u) :
    ∃ r k : ℕ, W ≤ r ∧ r < W+h ∧ g ∣ r ∧ u = r + k*h := by
  refine ⟨W+(u-W)%h, (u-W)/h, by omega, ?_, ?_, ?_⟩
  · have := Nat.mod_lt (u-W) hh
    omega
  · exact dvd_add hgW (((Nat.mod_modEq _ _).dvd_iff hg).mpr (Nat.dvd_sub hgu hgW))
  · have := Nat.mod_add_div (u-W) h
    rw [mul_comm ((u-W)/h)]
    omega

def width (h : ℕ) := 2*h*h + h

/-- A long jump between sites outside the neighborhoods of short descents
would force an obstruction in each of the h/g intermediate residue classes. -/
lemma obstruction (w : Rule x d) {n h g : ℕ} (hh : 0 < h) (hg : g ∣ h)
    (sp : Spans x d n h g) (ha : ¬used x d n (-(h : ℤ)))
    {i j L : ℕ} (hj : j < n) (hji : j ≤ i+1) (he : x j = x i + L)
    (hL : 2*width h ≤ L) (hd : g ∣ L)
    (hi0 : x i ∉ near (stops x n h) (width h))
    (hj0 : x j ∉ near (stops x n h) (width h))
    (u : ℕ) (hu : u < h) (hgu : g ∣ u) :
    ∃ z ∈ stops x n h, x i < z ∧ z ≡ x i + u [MOD h] := by
  let W := 2*h*h
  let b := W+u
  let v := x i+b
  have hw : width h = W+h := rfl
  have hp : 0 < W := by unfold W; positivity
  have h0 : x i ≠ 0 := fun eq => hi0 (mem_insert.mpr (.inl eq))
  have hb : W ≤ b ∧ b < width h := by unfold b; omega
  have hgW : g ∣ W := dvd_mul_of_dvd_right hg _
  have hgb : g ∣ b := dvd_add hgW hgu
  have hgv := Nat.dvd_sub hd hgb
  obtain ⟨r,k,hr,hr',hgr,eq⟩ :=
    middleDivision hh hg hgW hgv (show W ≤ L-b by omega)
  have hv : v ≡ x i + u [MOD h] := by
    show x i + (2*h*h + u) ≡ x i + u [MOD h]
    exact (Nat.mul_modulus_add_modEq_iff.mpr (Nat.ModEq.refl _)).add_left _
  have hv' : x i < v := by unfold v; omega
  have hp₁ := spansLarge sp ha hh hr hgr
  obtain ⟨j', _, hj', hjl⟩ := follow w hp₁ hj (by omega)
    (by intro z hz h1 h2; exact far hj0 hz (by omega) (by omega))
  have hjj := hjl (by omega)
  have hej : x j' = v+k*h := by unfold v; omega
  by_contra! hbad
  have hf : ∀ z ∈ stops x n h, v < z → z ≡ v [MOD h] → False := by
    intro z hz hlt hmod
    exact hbad z hz (hv'.trans hlt) (hmod.trans hv)
  obtain ⟨l, hl,el⟩ := followMultiple w hh ha v k (by omega) (j:=j') (by omega) hej hf
  have el' : x l = x i + b := el
  have hp₂ := spansLarge sp ha hh hb.1 hgb
  obtain ⟨p, _,ep,hpl⟩ := follow w hp₂ (j:=l) (by omega) (by omega)
    (by intro z hz h1 h2; exact far hi0 hz (by omega) (by omega))
  have := w.inj (show x p = x i by omega)
  have := hpl (by omega)
  omega

def aboveClass (B : Finset ℕ) (g v : ℕ) := B.filter (fun z => v < z ∧ z ≡ v [MOD g])

lemma manyStops (w : Rule x d) {n h g : ℕ} (hh : 0 < h) (hg : g ∣ h)
    (sp : Spans x d n h g) (ha : ¬used x d n (-(h : ℤ)))
    {i j L : ℕ} (hj : j < n) (hji : j ≤ i+1) (he : x j = x i + L)
    (hL : 2*width h ≤ L) (hd : g ∣ L)
    (hi0 : x i ∉ near (stops x n h) (width h))
    (hj0 : x j ∉ near (stops x n h) (width h)) :
    h/g ≤ (aboveClass (stops x n h) g (x i)).card := by
  have hgp := Nat.pos_of_dvd_of_pos hg hh
  let f := fun t => (x i+t*g)%h
  have hu (t : ℕ) (ht : t ∈ range (h/g)) : t*g < h := by
    have := Nat.mul_lt_mul_of_pos_right (mem_range.mp ht) hgp
    rwa [Nat.div_mul_cancel hg] at this
  have hf : Set.InjOn f (range (h/g)) := by
    intro t ht r hr heq
    have em : t*g ≡ r*g [MOD h] :=
      Nat.ModEq.add_left_cancel' (x i) heq
    unfold Nat.ModEq at em
    rw [Nat.mod_eq_of_lt (hu t ht), Nat.mod_eq_of_lt (hu r hr)] at em
    exact Nat.eq_of_mul_eq_mul_right hgp em
  have sub : (range (h/g)).image f ⊆ (aboveClass (stops x n h) g (x i)).image (fun z => z%h) := by
    intro v hv
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hv
    obtain ⟨z,hz,hlt,hmod⟩ := obstruction w hh hg sp ha hj hji he hL hd hi0 hj0
      (t*g) (hu t ht) (dvd_mul_left _ _)
    have hmg : z ≡ x i [MOD g] := (hmod.of_dvd hg).trans
      (Nat.add_mul_modulus_modEq_iff.mpr (Nat.ModEq.refl _))
    exact mem_image.mpr ⟨z, mem_filter.mpr ⟨hz,hlt,hmg⟩, hmod⟩
  have hc := (card_le_card sub).trans card_image_le
  rwa [card_image_of_injOn hf, card_range] at hc

lemma numMultiples {h g : ℕ} (hh : 0 < h) (hd : g ∣ h) :
    ((Ico 1 h).filter (fun b => g ∣ b)).card < h/g := by
  have hp := Nat.pos_of_dvd_of_pos hd hh
  have hm : 0 < h/g := Nat.div_pos (Nat.le_of_dvd hh hd) hp
  have sub : (Ico 1 h).filter (fun b => g ∣ b) ⊆ (Ico 1 (h/g)).image (fun t => t*g) := by
    intro b hb
    obtain ⟨hl, hg⟩ := mem_filter.mp hb
    obtain ⟨hl, hu⟩ := mem_Ico.mp hl
    have hbe := Nat.div_mul_cancel hg
    refine mem_image.mpr ⟨b/g, mem_Ico.mpr ⟨?_,?_⟩, hbe⟩
    · exact Nat.div_pos (Nat.le_of_dvd hl hg) hp
    · apply lt_of_mul_lt_mul_right _ (Nat.zero_le g)
      rw [hbe,Nat.div_mul_cancel hd]
      exact hu
  have := (card_le_card sub).trans card_image_le
  rw [Nat.card_Ico] at this
  omega

def covers (x : ℕ → ℕ) (n g b v : ℕ) :=
  ∃ j ∈ sources x n b, v < x j ∧ x j ≡ v [MOD g]

def witnesses (x : ℕ → ℕ) (n h g v : ℕ) :=
  (Ico 1 h).filter (fun b => covers x n g b v)

lemma witnessCount (w : Rule x d) (n h g v : ℕ) :
    (aboveClass (stops x n h) g v).card ≤ (witnesses x n h g v).card := by
  have sub : aboveClass (stops x n h) g v ⊆
      (witnesses x n h g v).biUnion (fun b => (sources x n b).image x) := by
    intro z hz
    obtain ⟨hz,hl,he⟩ := mem_filter.mp hz
    obtain ⟨b,hb,hzb⟩ := mem_biUnion.mp hz
    refine mem_biUnion.mpr ⟨b,mem_filter.mpr ⟨hb,?_⟩,hzb⟩
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hzb
    exact ⟨j,hj,hl,he⟩
  refine le_trans ((card_le_card sub).trans card_biUnion_le) ?_
  refine le_trans (sum_le_sum (g := fun _ => 1) (fun b _ =>
      card_image_le.trans (oneSource w n b))) ?_
  simp

def walls (x : ℕ → ℕ) (n h g M : ℕ) :=
  (range M).filter (fun v => h/g ≤ (witnesses x n h g v).card)

lemma wall_mem {n h g M v : ℕ} (hh : 0 < h) (hd : g ∣ h)
    (bound : ∀ b : ℕ, 0 < b → b < h → ¬g ∣ b → ∀ j ∈ sources x n b, x j ≤ M)
    (hc : h/g ≤ (witnesses x n h g v).card) : v ∈ walls x n h g M := by
  refine mem_filter.mpr ⟨mem_range.mpr ?_, hc⟩
  by_contra! hbad
  have sub : witnesses x n h g v ⊆ (Ico 1 h).filter (fun b => g ∣ b) := by
    intro b hb
    obtain ⟨hb,j,hj,hv,_⟩ := mem_filter.mp hb
    refine mem_filter.mpr ⟨hb, ?_⟩
    by_contra hn
    have := bound b (mem_Ico.mp hb).1 (mem_Ico.mp hb).2 hn j hj
    omega
  exact (not_lt.mpr (hc.trans (card_le_card sub))) (numMultiples hh hd)

lemma costPerLength (w : Rule x d) {n h g M b Z : ℕ} (_hg : 0 < g)
    (bound : ∀ j ∈ sources x n b, min (x j) M ≤ Z) :
    ((walls x n h g M).filter (covers x n g b)).card*g ≤ Z+g := by
  let S := (walls x n h g M).filter (covers x n g b)
  have he (v : ℕ) (hv : v ∈ S) : v < Z := by
    obtain ⟨hl,j,hj,hv',_⟩ := mem_filter.mp hv
    have := mem_range.mp (mem_filter.mp hl).1
    have := bound j hj
    omega
  have hf : Set.InjOn (fun v => v/g) S := by
    intro u hu v hv e
    obtain ⟨_,i,hi,_,hmi⟩ := mem_filter.mp hu
    obtain ⟨_,j,hj,_,hmj⟩ := mem_filter.mp hv
    have hij := card_le_one.mp (oneSource w n b) i hi j hj
    subst j
    have hm : u % g = v % g := hmi.symm.trans hmj
    have hh := Nat.mod_add_div u g
    rw [hm, show u/g=v/g from e, Nat.mod_add_div] at hh
    exact hh.symm
  have sub : S.image (fun v => v/g) ⊆ range (Z/g+1) := by
    intro t ht
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ht
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (he v hv).le))
  have hc := card_le_card sub
  rw [card_range, card_image_of_injOn hf] at hc
  refine le_trans (Nat.mul_le_mul_right g hc) ?_
  rw [add_mul,one_mul]
  exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _

lemma pairs (w : Rule x d) {n h g M : ℕ} (hg : 0 < g) (Z : ℕ → ℕ)
    (bound : ∀ b : ℕ, 0 < b → b < h → ∀ j ∈ sources x n b, min (x j) M ≤ Z b) :
    (walls x n h g M).card*g*(h/g) ≤ (∑ b ∈ Ico 1 h, Z b)+h*g := by
  let W := walls x n h g M
  have hw : W.card*(h/g) ≤ ∑ v ∈ W, (witnesses x n h g v).card := by
    simpa using sum_le_sum (s:=W) (f:=fun _ => h/g)
      (g:=fun v => (witnesses x n h g v).card) (fun _ hv => (mem_filter.mp hv).2)
  have eq : (∑ v ∈ W, (witnesses x n h g v).card) =
      ∑ b ∈ Ico 1 h, (W.filter (covers x n g b)).card := by
    simp only [witnesses, card_filter]
    rw [sum_comm]
  rw [eq] at hw
  rw [mul_right_comm]
  refine le_trans (Nat.mul_le_mul_right g hw) ?_
  rw [sum_mul]
  refine le_trans (sum_le_sum (g:=fun b => Z b + g)
    (fun b hb => costPerLength w hg (bound b (mem_Ico.mp hb).1 (mem_Ico.mp hb).2))) ?_
  rw [sum_add_distrib, sum_const, smul_eq_mul, Nat.card_Ico]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _

def Catches (x : ℕ → ℕ) (n g W : ℕ) (E F : Finset ℕ) :=
  ∀ i j L : ℕ, j ≤ n → j ≤ i+1 → x j = x i + L → W ≤ L → g ∣ L → x i ∈ E ∨ x j ∈ F

lemma unusedGap (w : Rule x d) {n g W : ℕ} (hg : 0 < g) {E F : Finset ℕ}
    (cut : Catches x n g W E F) :
    ∃ k : ℕ, W ≤ k ∧ k ≤ W+E.card+F.card+1 ∧ ¬used x d n ((k*g : ℕ) : ℤ) := by
  let f := fun k : ℕ => ((k*g : ℕ) : ℤ)
  let A := marked x n E
  let C := (range n).filter (fun i => x (i+1) ∈ F)
  let T := insert d ((A ∪ C).image (delta x))
  have sub : C.image (fun i => x (i+1)) ⊆ F := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
    exact (mem_filter.mp hi).2
  have hc := card_le_card sub
  rw [card_image_of_injective _ (fun i j he => Nat.succ.inj (w.inj he))] at hc
  have ha : A.card ≤ E.card := cardMarked w n E
  have ht : T.card ≤ E.card+F.card+1 := by
    refine le_trans (card_insert_le _ _) (Nat.add_le_add_right
      (le_trans card_image_le ((card_union_le _ _).trans ?_)) _)
    omega
  have hf : Function.Injective f := by
    intro k j he
    exact Nat.eq_of_mul_eq_mul_right hg (Int.ofNat_inj.mp he)
  have hn : ¬ (Icc W (W+E.card+F.card+1)).image f ⊆ T := by
    intro hs
    have := (card_le_card hs).trans ht
    rw [card_image_of_injective _ hf, Nat.card_Icc] at this
    omega
  obtain ⟨v,hv,hv'⟩ := not_subset.mp hn
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hv
  obtain ⟨hk0,hk1⟩ := mem_Icc.mp hk
  refine ⟨k,hk0,hk1,?_⟩
  rintro (he|⟨i,hi,he⟩)
  · exact hv' (mem_insert.mpr (.inl he))
  · apply hv'
    refine mem_insert.mpr (.inr (mem_image.mpr ⟨i,mem_union.mpr ?_,he⟩))
    unfold delta at he
    rcases cut i (i+1) (k*g) hi le_rfl (by omega)
        (hk0.trans (Nat.le_mul_of_pos_right _ hg)) (dvd_mul_left _ _) with h|h
    · exact .inl (mem_filter.mpr ⟨mem_range.mpr hi,h⟩)
    · exact .inr (mem_filter.mpr ⟨mem_range.mpr hi,h⟩)

lemma spanBound (w : Rule x d) {n g W : ℕ} (hg : 0 < g) (hw : 0 < W)
    {E F : Finset ℕ} (cut : Catches x n g W E F) :
    n ≤ 2*W*g + (2*g+6)*(E.card+F.card) + 2*g + 2*x 0 + 2 := by
  obtain ⟨k,hk,hl,ha⟩ := unusedGap w hg cut
  let L := k*g
  have hL : W ≤ L := hk.trans (Nat.le_mul_of_pos_right _ hg)
  let D := E ∪ F.image (fun z => z-L)
  have hd : D.card ≤ E.card + F.card :=
    (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  have hu : ∀ i < n, x i ∉ D → upLen x i < L := by
    intro i hi hx
    by_contra! hbad
    have hn : delta x i ≠ (L : ℤ) := fun he => ha (.inr ⟨i,hi,he⟩)
    unfold upLen at hbad
    unfold delta at hn
    have hb : x i + L < x (i+1) := by omega
    rcases w.block i (x i+L) (by omega) (.inl ⟨by omega,hb⟩) with ⟨j,hj,he⟩|he|⟨j,hj,he⟩
    · apply hx
      rcases cut i j L (by omega) (by omega) he hL (dvd_mul_left _ _) with h|h
      · exact mem_union.mpr (.inl h)
      · exact mem_union.mpr (.inr (mem_image.mpr ⟨x j,h,by omega⟩))
    · exact ha (.inl (show (L : ℤ) = d by omega))
    · exact ha (.inr ⟨j,by omega,show delta x j = (L : ℤ) by omega⟩)
  have hc := compactBound w D hu
  have hkg : L ≤ (W+E.card+F.card+1)*g := Nat.mul_le_mul_right g hl
  nlinarith

lemma catchPair (w : Rule x d) {n h g M : ℕ} (hh : 0 < h) (hd : g ∣ h)
    (sp : Spans x d (n+1) h g) (ha : ¬used x d (n+1) (-(h : ℤ)))
    (bound : ∀ b : ℕ, 0 < b → b < h → ¬g ∣ b → ∀ j ∈ sources x (n+1) b, x j ≤ M) :
    Catches x n g (2*width h) (near (stops x (n+1) h) (width h) ∪ walls x (n+1) h g M)
      (near (stops x (n+1) h) (width h)) := by
  intro i j L hj hji he hl hg
  by_cases hi0 : x i ∈ near (stops x (n+1) h) (width h)
  · exact .inl (mem_union.mpr (.inl hi0))
  by_cases hj0 : x j ∈ near (stops x (n+1) h) (width h)
  · exact .inr hj0
  have hc := manyStops w hh hd sp ha (j:=j) (by omega) hji he hl hg hi0 hj0
  exact .inl (mem_union.mpr (.inr (wall_mem hh hd bound
    (hc.trans (witnessCount w _ _ _ _)))))

/-! ## Counting by divisor and induction -/

def loss (g b : ℕ) := g / Nat.gcd g b

def weight (g b : ℕ) := if g ∣ b then (g/2)^5 else (Nat.gcd g b)^5

def part (h g t : ℕ) := (Ico 1 h).filter (fun b => loss g b = t)

def subtotal (h g t : ℕ) := ∑ b ∈ part h g t, weight g b

lemma loss_id (g b : ℕ) : loss g b * Nat.gcd g b = g :=
  Nat.div_mul_cancel (Nat.gcd_dvd_left g b)

lemma loss_pos {g : ℕ} (hg : 0 < g) (b : ℕ) : 0 < loss g b :=
  Nat.div_pos (Nat.le_of_dvd hg (Nat.gcd_dvd_left g b)) (Nat.gcd_pos_of_pos_left b hg)

lemma loss_one {g b : ℕ} (hg : 0 < g) : loss g b = 1 ↔ g ∣ b := by
  constructor
  · intro he
    have := loss_id g b
    rw [he,one_mul] at this
    exact this ▸ Nat.gcd_dvd_right g b
  · intro hd
    have he := Nat.gcd_eq_left hd
    unfold loss
    rw [he, Nat.div_self hg]

lemma sameGcd {g h t b : ℕ} (ht : 0 < t) (hb : b ∈ part h g t) :
    Nat.gcd g b = g/t := by
  have he := loss_id g b
  rw [(show loss g b = t from (mem_filter.mp hb).2)] at he
  exact (Nat.div_eq_of_eq_mul_right ht he.symm).symm

lemma partCard {g h t : ℕ} (hh : 0 < h) (hd : g ∣ h) (ht : 0 < t) :
    (part h g t).card ≤ h/g*t := by
  by_cases hn : (part h g t).Nonempty
  · obtain ⟨b,hb⟩ := hn
    have he := loss_id g b
    rw [(show loss g b=t from (mem_filter.mp hb).2), sameGcd ht hb] at he
    have hh' : h/g*t*(g/t) = h := by rw [mul_assoc, he, Nat.div_mul_cancel hd]
    have hf : g/t ∣ h := ⟨h/g*t, (mul_comm _ _).trans hh' |>.symm⟩
    have sub : part h g t ⊆ (Ico 1 h).filter (fun i => g/t ∣ i) := by
      intro i hi
      refine mem_filter.mpr ⟨(mem_filter.mp hi).1, ?_⟩
      rw [← sameGcd ht hi]
      exact Nat.gcd_dvd_right _ _
    have hl := (card_le_card sub).trans (numMultiples hh hf).le
    rw [Nat.div_eq_of_eq_mul_left (Nat.pos_of_dvd_of_pos hf hh) hh'.symm] at hl
    exact hl
  · simp [not_nonempty_iff_eq_empty.mp hn]

lemma firstPart {g h : ℕ} (hh : 0 < h) (hd : g ∣ h) :
    32*subtotal h g 1 ≤ h/g*g^5 := by
  have hgp := Nat.pos_of_dvd_of_pos hd hh
  have he : subtotal h g 1 = (part h g 1).card*(g/2)^5 := by
    unfold subtotal
    trans ∑ _ ∈ part h g 1, (g/2)^5
    · exact sum_congr rfl (fun b hb => if_pos ((loss_one hgp).mp (mem_filter.mp hb).2))
    · simp
  have hc : (part h g 1).card ≤ h/g := by simpa using partCard hh hd (t:=1) (by decide)
  have hp := Nat.pow_le_pow_left (show 2*(g/2) ≤ g by omega) 5
  rw [mul_pow] at hp
  rw [he,mul_left_comm]
  exact Nat.mul_le_mul hc hp

lemma tailFactor {t : ℕ} (ht : 2 ≤ t) : 8*t*(t-1)*t ≤ t^5 := by
  by_cases he : t=2
  · subst t; decide
  have hp := Nat.pow_le_pow_left (show 3 ≤ t by omega) 2
  have hl : 8*(t-1) ≤ t^3 := by
    nlinarith [Nat.mul_le_mul_right t hp, Nat.sub_le t 1]
  nlinarith only [Nat.mul_le_mul_left (t^2) hl]

lemma laterPart {g h : ℕ} (hh : 0 < h) (hd : g ∣ h) (t : ℕ) (ht : 2 ≤ t) :
    8*t*(t-1)*subtotal h g t ≤ h/g*g^5 := by
  have hgp := Nat.pos_of_dvd_of_pos hd hh
  have he : subtotal h g t = (part h g t).card*(g/t)^5 := by
    unfold subtotal
    trans ∑ _ ∈ part h g t, (g/t)^5
    · refine sum_congr rfl ?_
      intro b hb
      have hl : loss g b = t := (mem_filter.mp hb).2
      have hn : ¬g ∣ b := by rw [← loss_one hgp, hl]; omega
      rw [weight, if_neg hn, sameGcd (by omega) hb]
    · simp
  rw [he]
  have hc := partCard hh hd (t:=t) (by omega)
  calc
    _ ≤ 8*t*(t-1)*(h/g*t*(g/t)^5) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hc)
    _ = h/g * ((8*t*(t-1)*t) * (g/t)^5) := by ring
    _ ≤ h/g * (t^5*(g/t)^5) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (tailFactor ht))
    _ ≤ _ := by
      rw [← mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_div_le g t) 5)

lemma telescopeNat (B : ℕ → ℕ) (D : ℕ) (h1 : 32*B 1 ≤ D)
    (ht : ∀ t : ℕ, 2 ≤ t → 8*t*(t-1)*B t ≤ D) (u : ℕ) (hu : 1 ≤ u) :
    32*u*(∑ t ∈ Icc 1 u, B t)+4*D ≤ 5*u*D := by
  induction u,hu using Nat.le_induction with
  | base => simp; omega
  | succ u hu ih =>
    rw [sum_Icc_succ_top (by omega)]
    have hc := ht (u+1) (by omega)
    rw [Nat.add_sub_cancel] at hc
    apply Nat.le_of_mul_le_mul_left _ hu
    nlinarith only [Nat.mul_le_mul_left (u+1) ih, hc]

lemma totalWeight {g h : ℕ} (hh : 0 < h) (hd : g ∣ h) :
    32*g*(∑ b ∈ Ico 1 h, weight g b) + 4*(h/g*g^5) ≤ 5*g*(h/g*g^5) := by
  have hgp := Nat.pos_of_dvd_of_pos hd hh
  have hf : (↑(Ico 1 h) : Set ℕ).MapsTo (loss g) (↑(Icc 1 g) : Set ℕ) := by
    intro b _
    exact mem_Icc.mpr ⟨loss_pos hgp b, Nat.div_le_self _ _⟩
  have he : (∑ t ∈ Icc 1 g, subtotal h g t) = ∑ b ∈ Ico 1 h, weight g b :=
    sum_fiberwise_of_maps_to hf _
  rw [← he]
  exact telescopeNat _ _ (firstPart hh hd) (laterPart hh hd) g hgp

lemma wallCost {w s g R T : ℕ} (hg : 0 < g) (hs : 0 < s)
    (ht : 32*g*R + 4*(s*T) ≤ 5*g*(s*T)) (hb : w*g*s ≤ R+s*g*g) :
    32*((4*g+12)*w) ≤ 31*T + 32*((4*g+12)*g) := by
  have hw : 32*g*g*w+4*T ≤ 5*g*T+32*g*g*g := by
    apply Nat.le_of_mul_le_mul_left _ hs
    nlinarith only [ht,Nat.mul_le_mul_left (32*g) hb]
  have hj : (4*g+12)*(5*g) ≤ 31*g*g + 4*(4*g+12) := by
    zify
    nlinarith [sq_nonneg ((g:ℤ)-2)]
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hg hg)
  nlinarith only [Nat.mul_le_mul_left (4*g+12) hw,Nat.mul_le_mul_right T hj]

lemma scaledWeight (w : Rule x d) {n h g M : ℕ} (hh : 0 < h) (hd : g ∣ h) (A : ℕ)
    (bound : ∀ b : ℕ, 0 < b → b < h → ∀ j ∈ sources x n b,
      min (x j) M ≤ A * weight g b) :
    32*((4*g+12)*(walls x n h g M).card) ≤
      31*(A*g^5) + 32*((4*g+12)*g) := by
  have hg := Nat.pos_of_dvd_of_pos hd hh
  have hs := Nat.div_pos (Nat.le_of_dvd hh hd) hg
  have hb := pairs w hg (fun b => A * weight g b) bound
  rw [← mul_sum] at hb
  have hc : h/g*g*g = h*g := by rw [Nat.div_mul_cancel hd]
  refine wallCost hg hs (R:=A*(∑ b ∈ Ico 1 h, weight g b)) ?_ (by rw [hc]; exact hb)
  nlinarith only [Nat.mul_le_mul_left A (totalWeight hh hd)]

def budget (a h : ℕ) := 10000*h^4 + 160*a

lemma smallPart {h g a z : ℕ} (hh : 0 < h) (hgh : g ≤ h)
    (hz : z ≤ h*(2*width h+1)+1) :
    32*(8*width h*g+(4*g+12)*(2*z)+(4*g+12)*g+4*g+5*a+8) ≤ budget a h := by
  have h₁ : h ≤ h^2 := by nlinarith
  have h₂ : h^2 ≤ h^3 := by nlinarith [Nat.mul_le_mul_left (h^2) hh]
  have h₃ : h^3 ≤ h^4 := by nlinarith [Nat.mul_le_mul_left (h^3) hh]
  have hw : width h ≤ 3*h^2 := by unfold width; nlinarith
  have hv : z ≤ 8*h^3 := by nlinarith [Nat.mul_le_mul_left h hw]
  have hg : 4*g+12 ≤ 16*h := by omega
  have heu : 8*width h*g ≤ 24*h^3 := by nlinarith only [Nat.mul_le_mul hw hgh]
  have hev : (4*g+12)*(2*z) ≤ 256*h^4 := by
    nlinarith only [Nat.mul_le_mul hg hv]
  have hew : (4*g+12)*g ≤ 16*h^2 := by nlinarith only [Nat.mul_le_mul hg hgh]
  unfold budget
  omega

lemma sumBound {n a g h z c u : ℕ} (hh : 0 < h) (hd : g ∣ h)
    (hz : z ≤ h*(2*width h+1)+1) (hu : u ≤ z+c)
    (hc : 32*((4*g+12)*c) ≤ 31*(budget a h*g^5) + 32*((4*g+12)*g))
    (ht : n ≤ 2*(2*width h)*g + (2*g+6)*(u+z) + 2*g + 2*a + 2) :
    a + 2*(n+1) + 2 ≤ budget a h*g^5 := by
  have hg := Nat.pos_of_dvd_of_pos hd hh
  have hs := smallPart (a:=a) hh (Nat.le_of_dvd hh hd) hz
  have hp := Nat.le_mul_of_pos_right (budget a h) (pow_pos hg 5)
  nlinarith only [hs,hp,hc,ht,Nat.mul_le_mul_left (2*g+6) hu]

lemma absentBefore (w : Rule x d) {b n j : ℕ} (hj : j ∈ sources x n b) :
    ¬used x d j (-(b : ℤ)) := by
  have he : delta x j = -(b : ℤ) := (mem_filter.mp hj).2
  rintro (hd|⟨l,hl,el⟩)
  · exact w.seed j (he.trans hd)
  · have := w.dif (he.trans el.symm)
    omega

/-- Descend in the generator g. Every source of a length b not divisible by g
occurs at an earlier scale, as the prefix just before b also omits -b. -/
theorem polynomialBudget (w : Rule x d) {h : ℕ} (hh : 0 < h) (g n : ℕ)
    (hd : g ∣ h) (sp : Spans x d n h g) (ha : ¬used x d n (-(h : ℤ))) :
    x 0 + 2*n + 2 ≤ budget (x 0) h*g^5 := by
  induction g using Nat.strong_induction_on generalizing n with
  | h g ih =>
    have hg := Nat.pos_of_dvd_of_pos hd hh
    cases n with
    | zero =>
      have hp := Nat.le_mul_of_pos_right (budget (x 0) h) (pow_pos hg 5)
      have := pow_pos hh 4
      unfold budget at *
      omega
    | succ n =>
      let A := budget (x 0) h
      let M := A*(g/2)^5
      have prior : ∀ b : ℕ, 0 < b → b < h → ¬g ∣ b → ∀ j ∈ sources x (n+1) b,
          x j ≤ A*(Nat.gcd g b)^5 := by
        intro b hb hbh hb' j hj
        have hjn : j < n+1 := mem_range.mp (mem_filter.mp hj).1
        have hspan := spansGrow hg hd sp hjn.le hb hbh hb' (absentBefore w hj)
        have hfg := Nat.gcd_dvd_left g b
        have hf : 2*Nat.gcd g b ≤ g := double_le_of_dvd_ne hg hfg (by
          intro he
          exact hb' (he ▸ Nat.gcd_dvd_right g b))
        have hu := ih (Nat.gcd g b) (by omega) j (hfg.trans hd) hspan
          (fun he => ha (usedMono hjn.le he))
        have := w.bound j
        unfold A
        omega
      have clamp : ∀ b : ℕ, 0 < b → b < h → ¬g ∣ b →
          ∀ j ∈ sources x (n+1) b, x j ≤ M := by
        intro b hb hbh hb' j hj
        have hf := double_le_of_dvd_ne hg (Nat.gcd_dvd_left g b) (by
          intro he
          exact hb' (he ▸ Nat.gcd_dvd_right g b))
        exact (prior b hb hbh hb' j hj).trans (Nat.mul_le_mul_left A
          (Nat.pow_le_pow_left (by omega) 5))
      have scaled : ∀ b : ℕ, 0 < b → b < h → ∀ j ∈ sources x (n+1) b,
          min (x j) M ≤ A*weight g b := by
        intro b hb hbh j hj
        by_cases hb' : g ∣ b
        · rw [weight, if_pos hb']
          exact min_le_right _ _
        · rw [weight, if_neg hb']
          exact (min_le_left _ _).trans (prior b hb hbh hb' j hj)
      let B := near (stops x (n+1) h) (width h)
      let C := walls x (n+1) h g M
      have hw : 0 < 2*width h := by unfold width; positivity
      have hc := scaledWeight w hh hd A scaled
      have ht := spanBound w hg hw (catchPair w hh hd sp ha clamp)
      have hz : B.card ≤ h*(2*width h+1)+1 :=
        (nearCard _ _).trans (Nat.add_le_add_right
          (Nat.mul_le_mul_right _ (stopsCard w _ _)) _)
      exact sumBound hh hd hz (card_union_le B C) hc ht

def deadline (a H : ℕ) := (5000*H^4 + 80*a)*H^5

lemma deadlineMono (a : ℕ) {h H : ℕ} (hle : h ≤ H) : deadline a h ≤ deadline a H := by
  unfold deadline
  gcongr

theorem polyHit (w : Rule x d) (H h : ℕ) (hh : 1 ≤ h) (hle : h ≤ H) :
    used x d (deadline (x 0) H) (-(h : ℤ)) := by
  refine usedMono (deadlineMono _ hle) ?_
  by_contra ha
  have := polynomialBudget w hh h _ (dvd_refl h) (selfSpans _ _ _ _) ha
  unfold deadline budget at this
  nlinarith

end
end KWalk

theorem OMA.solution : OMA.R_oeis_a257879_R1_H1_R2.H1 := by
  intro a d H h n hh hle hn
  apply (KWalk.state_mem_iff a d n 0 _).2.mpr
  have ht : KWalk.deadline (KWalk.xTerm a d 0) H ≤ n := hn
  exact KWalk.usedMono ht (KWalk.polyHit (KWalk.rule a d) H h hh hle)
