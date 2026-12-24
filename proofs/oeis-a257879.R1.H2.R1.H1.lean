import OMAReductions.R_oeis_a257879_R1_H2_R1

-- Credit: @a458312
-- Rule invariants from the original reduction by @perturbedmuffin.
-- Initial descents for label 1 appeared in the A257879 note by @PythonProgrammer77.
-- See @JJYYY-JJY for qualitative negative coverage in the A257876 notes.
-- The predecessor-chain idea is also in @Cameron-Lyons's A257879 notes.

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

section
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
end

section
variable {x : ℕ → ℕ} {d : ℤ}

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
end

section
variable {x : ℕ → ℕ} {d : ℤ}

def used (x : ℕ → ℕ) (d : ℤ) (n : ℕ) (e : ℤ) : Prop :=
  e = d ∨ ∃ i < n, delta x i = e

lemma usedMono {m n : ℕ} {e : ℤ} (hmn : m ≤ n) (h : used x d m e) : used x d n e := by
  rcases h with he|⟨j, hj, he⟩
  · exact Or.inl he
  · exact Or.inr ⟨j, by omega, he⟩
end

section
variable {x : ℕ → ℕ} {d : ℤ}

def sources (x : ℕ → ℕ) (n b : ℕ) :=
  (range n).filter (fun j => delta x j = -(b : ℤ))

/-- Sites below a short downward step's source in the same residue class. -/
def below (x : ℕ → ℕ) (n h b : ℕ) :=
  (sources x n b).biUnion fun j =>
    (Icc 1 (x j / h)).image fun k => x j - k*h

def exceptions (x : ℕ → ℕ) (n h : ℕ) :=
  insert 0 ((Ico 1 h).biUnion (below x n h))

lemma except_of_short {i j k n h b : ℕ} (hh : 1 ≤ h) (hj : j < n)
    (hk : 1 ≤ k) (he : x j = x i + k*h)
    (hb : 1 ≤ b) (hbh : b < h) (hd : delta x j = -(b : ℤ)) :
    x i ∈ exceptions x n h := by
  refine mem_insert.mpr (.inr (mem_biUnion.mpr ⟨b, mem_Ico.mpr ⟨hb, hbh⟩,
    mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨mem_range.mpr hj, hd⟩, ?_⟩⟩))
  exact mem_image.mpr ⟨k, mem_Icc.mpr ⟨hk, (Nat.le_div_iff_mul_le hh).mpr (by omega)⟩, by omega⟩

lemma oneSource (w : Rule x d) (n b : ℕ) : (sources x n b).card ≤ 1 := by
  refine card_le_one.mpr ?_
  intro i hi j hj
  exact w.dif ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)

lemma sourceBound (w : Rule x d) {b t : ℕ}
    (hu : used x d t (-(b : ℤ))) {j n : ℕ} (hj : j ∈ sources x n b) : x j ≤ x 0 + 2*t := by
  have he : delta x j = -(b : ℤ) := (mem_filter.mp hj).2
  rcases hu with hs|⟨l, hl, hf⟩
  · exact (w.seed j (he.trans hs)).elim
  · have := w.dif (he.trans hf.symm)
    have := w.bound j
    omega

lemma belowBound (w : Rule x d) (n h : ℕ) {b t : ℕ}
    (hu : used x d t (-(b : ℤ))) : (below x n h b).card * h ≤ x 0 + 2*t := by
  unfold below
  refine le_trans (Nat.mul_le_mul_right h card_biUnion_le) ?_
  rw [sum_mul]
  refine le_trans (sum_le_sum (g := fun _ => x 0 + 2*t) ?_) ?_
  · intro j hj
    refine le_trans (Nat.mul_le_mul_right h card_image_le) ?_
    simpa using (Nat.div_mul_le_self (x j) h).trans (sourceBound w hu hj)
  · simpa using Nat.mul_le_mul_right (x 0 + 2*t) (oneSource w n b)

/-- Budget the short steps by their separate first-use times. -/
lemma exceptionBound (w : Rule x d) (n h : ℕ) (T : ℕ → ℕ)
    (ht : ∀ b : ℕ, 1 ≤ b → b < h → used x d (T b) (-(b : ℤ))) :
    (exceptions x n h).card * h ≤ (∑ b ∈ Ico 1 h, (x 0 + 2*T b)) + h := by
  refine le_trans (Nat.mul_le_mul_right h (card_insert_le _ _)) ?_
  rw [add_mul, one_mul]
  apply Nat.add_le_add_right
  refine le_trans (Nat.mul_le_mul_right h card_biUnion_le) ?_
  rw [sum_mul]
  exact sum_le_sum (fun b hb => belowBound w n h (ht b (mem_Ico.mp hb).1 (mem_Ico.mp hb).2))
end

section
variable {x : ℕ → ℕ} {d : ℤ}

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

/-- Beyond exceptional sites, a chain of k predecessors takes at least k steps. -/
lemma chainDelay (w : Rule x d) {n h : ℕ}
    (hh : 1 ≤ h) (ha : ¬used x d n (-(h : ℤ)))
    {i : ℕ} (hi : x i ∉ exceptions x n h) (k : ℕ)
    {j : ℕ} (hj : j < n) (he : x j = x i + k*h) : i + k ≤ j := by
  induction k generalizing j with
  | zero =>
    simp only [zero_mul, add_zero] at he ⊢
    exact (w.inj he).symm.le
  | succ k ih =>
    have hp : x i ≠ 0 := fun h0 => hi (mem_insert.mpr (.inl h0))
    have hb : ∀ b : ℕ, 0 < b → b < h → delta x j ≠ -(b : ℤ) := by
      intro b hpos hlt hd
      exact hi (except_of_short hh hj (by omega) he hpos hlt hd)
    rw [Nat.succ_mul] at he
    obtain ⟨l, hl, el⟩ := priorOfNoShort w hh ha hb hj (by omega)
    have := ih (j := l) (by omega) (by omega)
    omega

def marked (x : ℕ → ℕ) (n : ℕ) (E : Finset ℕ) := (range n).filter (fun i => x i ∈ E)

lemma cardMarked (w : Rule x d) (n : ℕ) (E : Finset ℕ) : (marked x n E).card ≤ E.card := by
  have h : (marked x n E).image x ⊆ E := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
    exact (mem_filter.mp hi).2
  simpa [card_image_of_injective _ w.inj] using card_le_card h

/-- At most one difference comes from each marked origin. Allow one further exception for d. -/
lemma avoidMarked (w : Rule x d) (n : ℕ) (E : Finset ℕ) {h : ℕ} (hh : 1 ≤ h) :
    ∃ k : ℕ, 2 ≤ k ∧ k ≤ E.card+3 ∧ ((k*h : ℕ) : ℤ) ≠ d ∧
      ∀ i < n, x i ∈ E → delta x i ≠ ((k*h : ℕ) : ℤ) := by
  let f := fun k : ℕ => ((k*h : ℕ) : ℤ)
  let T := (marked x n E).image (delta x)
  have hc : (insert d T).card ≤ E.card+1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right
      (card_image_le.trans (cardMarked w n E)) _)
  have hf : Function.Injective f := by
    intro k j he
    exact Nat.eq_of_mul_eq_mul_right hh (Int.ofNat_inj.mp he)
  have hbig : ((Icc 2 (E.card+3)).image f).card = E.card+2 := by
    rw [card_image_of_injective _ hf, Nat.card_Icc]
    omega
  have hn : ¬ (Icc 2 (E.card+3)).image f ⊆ insert d T := by
    intro sub
    have := card_le_card sub
    omega
  obtain ⟨v, hv, hnot⟩ := not_subset.mp hn
  obtain ⟨k, hk, rfl⟩ := mem_image.mp hv
  refine ⟨k, (mem_Icc.mp hk).1, (mem_Icc.mp hk).2, ?_, ?_⟩
  · exact fun he => hnot (mem_insert.mpr (.inl he))
  · intro i hi hx he
    exact hnot (mem_insert.mpr (.inr (mem_image.mpr
      ⟨i, mem_filter.mpr ⟨mem_range.mpr hi, hx⟩, he⟩)))

lemma unmarkedJump (w : Rule x d) {n h k : ℕ}
    (hh : 1 ≤ h)
    (ha : ¬used x d (n+1) (-(h : ℤ)))
    (hk : 2 ≤ k) (hk0 : ((k*h : ℕ) : ℤ) ≠ d)
    (hk1 : ∀ i < n, x i ∈ exceptions x (n+1) h → delta x i ≠ ((k*h : ℕ) : ℤ))
    {i : ℕ} (hi : i < n) (hx : x i ∉ exceptions x (n+1) h) : upLen x i < k*h := by
  have hn : ∀ j < n, delta x j ≠ ((k*h : ℕ) : ℤ) := by
    intro j hj he
    rcases Classical.em (x j ∈ exceptions x (n+1) h) with hl|hu
    · exact hk1 j hj hl he
    unfold delta at he
    have := chainDelay w hh ha hu k (j := j+1) (by omega) (by omega)
    omega
  have hg : 0 < k*h := Nat.mul_pos (by omega) hh
  by_contra! hbad
  unfold upLen at hbad
  have hne := hn i hi
  unfold delta at hne
  have hb : x i + k*h < x (i+1) := by omega
  rcases w.block i (x i + k*h) (by omega) (.inl ⟨by omega, hb⟩) with ⟨j,hj,he⟩|he|⟨j,hj,he⟩
  · have := chainDelay w hh ha hx k (j := j) (by omega) he
    omega
  · exact hk0 (by omega)
  · exact hn j (by omega) (by omega)
end

section
variable {x : ℕ → ℕ} {d : ℤ}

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

lemma sharpTime (w : Rule x d) {n h : ℕ} (hh : 1 ≤ h)
    (ha : ¬used x d (n+1) (-(h : ℤ))) :
    n ≤ 2*((exceptions x (n+1) h).card+3)*h + 6*(exceptions x (n+1) h).card +
      2*x 0 + 2 := by
  let E := exceptions x (n+1) h
  obtain ⟨k, hk, hl, hk0, hk1⟩ := avoidMarked w n E hh
  have hc := compactBound w E (K:=k*h)
    (fun _ => unmarkedJump w hh ha hk hk0 hk1)
  have := Nat.mul_le_mul_right h hl
  unfold E at *
  rw [mul_assoc]
  omega
end

section
variable {x : ℕ → ℕ} {d : ℤ}

def cutoff (a h : ℕ) := (h+1)^3 * 5^h * (a+1)

lemma five (h : ℕ) (hh : 1 ≤ h) : 5 ≤ 5^h := by
  simpa using Nat.pow_le_pow_right (show 0 < 5 by omega) hh

lemma seriesStep (a h S : ℕ) (hh : 1 ≤ h)
    (ih : 2*(S+h) ≤ h^3*5^h*(a+1)) :
    2*(S+(a+2*cutoff a h)+(h+1)) ≤ (h+1)^3*5^(h+1)*(a+1) := by
  have hp := Nat.mul_le_mul_right (a+1) (five h hh)
  have he : h^3 + 4*(h+1)^3 + 1 ≤ 5*(h+1)^3 := by nlinarith
  have := Nat.mul_le_mul_right (5^h*(a+1)) he
  unfold cutoff
  rw [pow_succ 5]
  nlinarith

lemma series (a h : ℕ) (hh : 1 ≤ h) :
    2*((∑ b ∈ Ico 1 h, (a + 2 * cutoff a b)) + h) ≤ h^3 * 5^h * (a+1) := by
  induction h, hh using Nat.le_induction with
  | base => simp; omega
  | succ h hh ih =>
    rw [sum_Ico_succ_top hh]
    exact seriesStep a h _ hh ih

lemma cutoffBudget (a h c : ℕ) (hh : 1 ≤ h) (hc : 2*(c*h) ≤ h^3*5^h*(a+1)) :
    2*(c+3)*h + 6*c + 2*a + 3 < cutoff a h := by
  have hc' : 2*c ≤ h^2*5^h*(a+1) := by
    apply Nat.le_of_mul_le_mul_right _ hh
    convert hc using 1 <;> ring
  have hp := Nat.mul_le_mul_right (a+1) (five h hh)
  have hlo : 3*h*(5^h*(a+1)) ≥ 15*h := by
    have := Nat.mul_le_mul_left (3*h) (show 5 ≤ 5^h*(a+1) by omega)
    nlinarith
  unfold cutoff
  nlinarith

theorem exponential (w : Rule x d) (h : ℕ) (hh : 1 ≤ h) :
    used x d (cutoff (x 0) h) (-(h : ℤ)) := by
  induction h using Nat.strong_induction_on with
  | h h ih =>
    by_contra ha
    have hp : 0 < cutoff (x 0) h := by unfold cutoff; positivity
    let n := cutoff (x 0) h - 1
    have hn : n+1 = cutoff (x 0) h := by unfold n; omega
    rw [← hn] at ha
    have hb := exceptionBound w (n+1) h (cutoff (x 0)) (fun b hb hl => ih b hl hb)
    have hc := (Nat.mul_le_mul_left 2 hb).trans (series (x 0) h hh)
    have hl := cutoffBudget _ h _ hh hc
    have := sharpTime w hh ha
    omega

lemma cutoffMono (a : ℕ) {h H : ℕ} (hH : h ≤ H) : cutoff a h ≤ cutoff a H := by
  unfold cutoff
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul
    (Nat.pow_le_pow_left (Nat.add_le_add_right hH 1) 3)
    (Nat.pow_le_pow_right (show 0 < 5 by omega) hH))

theorem exponentialPrefix (a : ℕ) (d : ℤ) (H h : ℕ) (hh : 1 ≤ h) (hle : h ≤ H) :
    -(h : ℤ) ∈ (state a d ((H+1)^3 * 5^H * (a+1))).2 := by
  apply (state_mem_iff a d _ 0 _).2.mpr
  exact usedMono (cutoffMono a hle) (exponential (rule a d) h hh)
end

section
lemma indexD (a : ℕ) (d : ℤ) (i : ℕ) :
    dSeq a d (i+1) = (state a d i).2.getD 0 0 := by
  have hl := (inv a d i).2.2.2.1
  change (state a d (i+1)).2.reverse.getD i 0 = _
  rw [snd_getD_le a d i (i+1) i (by omega) (by omega),
    List.getD_eq_getElem _ _ (by rw [List.length_reverse, hl]; omega),
    List.getElem_reverse, List.getD_eq_getElem _ _ (by omega)]
  apply getElem_congr_idx
  omega

lemma deltaD (a : ℕ) (d : ℤ) (i : ℕ) :
    dSeq a d (i+2) = delta (xTerm a d) i := by
  have hs : state a d (i+1) =
      (xTerm a d (i+1) :: (state a d i).1, delta (xTerm a d) i :: (state a d i).2) :=
    step_lists (state a d i).1 (state a d i).2
  rw [indexD, hs]
  rfl
end


end
end KWalk

open KWalk

theorem OMA.solution : OMA.R_oeis_a257879_R1_H2_R1.H1 := by
  intro a d b _ hb
  have ht : used (xTerm a d) d (cutoff a b) (-(b:ℤ)) :=
    exponential (rule a d) b hb
  rcases ht with hs | ⟨i,hi,he⟩
  · exact ⟨1,by omega,by omega,(indexD a d 0).trans hs.symm⟩
  · unfold cutoff at hi
    exact ⟨i+2,by omega,by omega,(deltaD a d i).trans he⟩
