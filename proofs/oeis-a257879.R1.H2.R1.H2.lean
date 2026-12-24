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

section
variable {x : ℕ → ℕ} {d : ℤ}

def tri (k : ℕ) := ∑ i ∈ range (k+1), i

@[simp] lemma tri0 : tri 0 = 0 := by simp [tri]
lemma triStep (k : ℕ) : tri (k+1) = tri k + (k+1) := by
  unfold tri
  exact sum_range_succ _ _

lemma triDouble (k : ℕ) : 2*tri k = k*(k+1) := by
  unfold tri
  rw [mul_comm,sum_range_id_mul_two,Nat.add_sub_cancel,mul_comm]

lemma triLarge (k : ℕ) : k ≤ tri k := by
  cases k with
  | zero => simp
  | succ k => rw [triStep]; omega

lemma chooseStart {a m : ℕ} (hm : tri m < a) :
    ∃ k : ℕ, m ≤ k ∧ tri k < a ∧ a ≤ tri (k+1) := by
  let k := Nat.findGreatest (fun j => tri j < a) a
  have hk : m ≤ k := Nat.le_findGreatest (by have := triLarge m; omega) hm
  have he : tri k < a := by
    by_cases hz : k = 0
    · rw [hz,tri0]; omega
    have ht := Nat.findGreatest_of_ne_zero (show Nat.findGreatest (fun j => tri j < a) a = k from rfl) hz
    exact ht
  refine ⟨k,hk,he,?_⟩
  by_contra! h
  have hl : k+1 ≤ k := Nat.le_findGreatest (by have := triLarge (k+1); omega) h
  omega

lemma noRepeat (w : Rule x d) (i : ℕ) : ¬used x d i (delta x i) := by
  rintro (he|⟨j,hj,he⟩)
  · exact w.seed i he
  · have := w.dif he
    omega

lemma decreases {k : ℕ} (hi : ∀ j < k, x (j+1)+(j+1) = x j) :
    ∀ j ≤ k, x k ≤ x j := by
  induction k with
  | zero => intro j hj; have : j = 0 := by omega
            rw [this]
  | succ k ih =>
    intro j hj
    rcases lt_or_eq_of_le hj with hl|rfl
    · have h := ih (fun i hii => hi i (by omega)) j (by omega)
      have := hi k (by omega)
      omega
    · exact le_rfl

lemma initial (w : Rule x d) (hd : 0 ≤ d) {k : ℕ} (hk : tri k < x 0) :
    x k + tri k = x 0 ∧ ∀ j < k, x (j+1)+(j+1) = x j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [triStep] at hk ⊢
    obtain ⟨h0,hi⟩ := ih (by omega)
    have hmono : ∀ j ≤ k, x k ≤ x j := decreases hi
    let v := x k - (k+1)
    have hv : 1 ≤ v := by unfold v; omega
    have hV : x k = v+(k+1) := by unfold v; omega
    have hn : x k ≠ x (k+1) := w.inj.ne (by omega)
    have hs : x (k+1) = v := by
      by_cases h : x k < x (k+1) ∨ x (k+1) < v
      · have hb : (x k < x (k+1) ∧ v < x (k+1)) ∨
            (x (k+1) < v ∧ v < x k) := by omega
        rcases w.block k v hv hb with ⟨j,hj,he⟩|he|⟨j,hj,he⟩
        · have := hmono j hj; omega
        · omega
        · have := hi j hj
          unfold delta at he
          omega
      by_contra hne
      let j := x k - x (k+1) - 1
      have hj : j < k := by unfold j; omega
      have he := hi j hj
      apply noRepeat w k
      exact .inr ⟨j,hj,by unfold delta; unfold j at *; omega⟩
    constructor
    · omega
    · intro j hj
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h|rfl
      · exact hi j h
      · omega
end

section
variable {x : ℕ → ℕ} {d : ℤ}

def climbing (x : ℕ → ℕ) (l i : ℕ) := (Ico l i).filter (fun j => x j < x (j+1))
def dropping (x : ℕ → ℕ) (l i : ℕ) := (Ico l i).filter (fun j => x (j+1) < x j)

lemma stretchCount (w : Rule x d) {l i : ℕ} (_hi : l ≤ i) :
    (climbing x l i).card + (dropping x l i).card = i-l := by
  have he : dropping x l i = (Ico l i).filter (fun j => ¬ x j < x (j+1)) := by
    ext j
    have := w.inj.ne (show j ≠ j+1 by omega)
    simp only [dropping,mem_filter,mem_Ico]
    omega
  unfold climbing
  rw [he,card_filter_add_card_filter_not,Nat.card_Ico]

lemma stretchDist (x : ℕ → ℕ) {l i : ℕ} (hi : l ≤ i) :
    (∑ j ∈ dropping x l i, dnLen x j) + x i =
      x l + ∑ j ∈ climbing x l i, upLen x j := by
  unfold dropping climbing
  rw [sum_filter,sum_filter]
  induction i,hi using Nat.le_induction with
  | base => simp
  | succ i hi ih =>
    rw [sum_Ico_succ_top hi, sum_Ico_succ_top hi]
    unfold upLen dnLen at *
    split_ifs <;> omega

lemma smallRises (w : Rule x d) {l i b : ℕ} (hb : 0 < b)
    (hu : ∀ j ∈ Ico l i, upLen x j < b) :
    (climbing x l i).card < b ∧ ∑ j ∈ climbing x l i, upLen x j ≤ tri (b-1) := by
  let T := climbing x l i
  have sub : T.image (upLen x) ⊆ Ico 1 b := by
    intro v hv
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    obtain ⟨hle, he⟩ := mem_filter.mp hj
    exact mem_Ico.mpr ⟨Nat.sub_pos_of_lt he,hu j hle⟩
  have ht : T ⊆ rises x i := by
    intro j hj
    have h := mem_filter.mp hj
    exact mem_rises.mpr ⟨(mem_Ico.mp h.1).2,h.2⟩
  have hf : Set.InjOn (upLen x) T :=
    (injUp w i).mono (by intro j hj; exact ht hj)
  have hc := card_le_card sub
  rw [card_image_of_injOn hf,Nat.card_Ico] at hc
  change T.card < b ∧ _
  refine ⟨by omega,?_⟩
  have hl : T.image (upLen x) ⊆ range b :=
    fun v hv => mem_range.mpr (mem_Ico.mp (sub hv)).2
  have he := sum_le_sum_of_subset_of_nonneg (f:=fun v : ℕ => v) hl
    (by intro v _ _; omega)
  rw [sum_image hf] at he
  unfold tri
  rw [Nat.sub_add_cancel hb]
  exact he

lemma largeFalls (w : Rule x d) {l i k : ℕ}
    (usedAll : ∀ h : ℕ, 1 ≤ h → h ≤ k → used x d l (-(h : ℤ))) :
    (dropping x l i).card*(k+1) ≤ ∑ j ∈ dropping x l i, dnLen x j := by
  have h : ∀ j ∈ dropping x l i, k+1 ≤ dnLen x j := by
    intro j hj
    obtain ⟨hi,hj⟩ := mem_filter.mp hj
    by_contra! hbad
    have hm := usedAll (dnLen x j) (Nat.sub_pos_of_lt hj) (by omega)
    apply noRepeat w j
    rw [show delta x j = -((dnLen x j : ℕ) : ℤ) by unfold delta dnLen; omega]
    exact usedMono (mem_Ico.mp hi).1 hm
  simpa using sum_le_sum (f:=fun _ => k+1) (g:=dnLen x) h

lemma stretchBound (w : Rule x d) {l i k b : ℕ} (hi : l ≤ i) (hb : 1 ≤ b)
    (usedAll : ∀ h : ℕ, 1 ≤ h → h ≤ k → used x d l (-(h : ℤ)))
    (hu : ∀ j ∈ Ico l i, upLen x j < b) :
    x i ≤ x l + tri (b-1) ∧
    (x i < x l → k+1+x i ≤ x l + tri (b-1)) ∧
    (dropping x l i).card*(k+1)+x i ≤ x l + tri (b-1) := by
  have ha := (smallRises w hb hu).2
  have hd := stretchDist x hi
  have hc := largeFalls w (i:=i) usedAll
  refine ⟨by omega,?_,by omega⟩
  intro hl
  have hp : 1 ≤ (dropping x l i).card := by
    by_contra! he
    have hz : dropping x l i = ∅ := card_eq_zero.mp (by omega)
    rw [hz, sum_empty] at hd
    omega
  have := Nat.mul_le_mul_right (k+1) hp
  omega
end

section
variable {x : ℕ → ℕ} {d : ℤ}

lemma triPrev {b : ℕ} (hb : 1 ≤ b) : tri (b-1) + b = tri b := by
  have := triStep (b-1)
  rw [Nat.sub_add_cancel hb] at this
  exact this.symm

/-- While the short rises sum to at most tri(b-1), no earlier point can
block a positive jump of length b from the new floor. -/
lemma freeAbove (w : Rule x d) {l i k b : ℕ} (hi : l ≤ i) (hb : 1 ≤ b)
    (hk : tri b < k)
    (past : ∀ j < l, x l + tri b < x j)
    (usedAll : ∀ h : ℕ, 1 ≤ h → h ≤ k → used x d l (-(h : ℤ)))
    (hu : ∀ j ∈ Ico l i, upLen x j < b) :
    ∀ j ≤ i, x j ≠ x i + b := by
  intro j hj he
  have hp := triPrev hb
  rcases lt_or_ge j l with hl|hl
  · have := past j hl
    have := (stretchBound w hi hb usedAll hu).1
    omega
  · have hshort : ∀ t ∈ Ico j i, upLen x t < b := by
      intro t ht
      exact hu t (mem_Ico.mpr ⟨hl.trans (mem_Ico.mp ht).1,(mem_Ico.mp ht).2⟩)
    have hused : ∀ h : ℕ, 1 ≤ h → h ≤ k → used x d j (-(h : ℤ)) :=
      fun h hh hle => usedMono hl (usedAll h hh hle)
    have := (stretchBound w hj hb hused hshort).2.1 (by omega)
    omega

lemma noLongRise (w : Rule x d) {l n k b : ℕ} (hb : 1 ≤ b)
    (hk : tri b < k)
    (past : ∀ j < l, x l + tri b < x j)
    (usedAll : ∀ h : ℕ, 1 ≤ h → h ≤ k → used x d l (-(h : ℤ)))
    (ha : ¬used x d n (b : ℤ)) :
    ∀ i ∈ Ico l n, upLen x i < b := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    obtain ⟨hl,hn⟩ := mem_Ico.mp hi
    have hs : ∀ j ∈ Ico l i, upLen x j < b := by
      intro j hj
      obtain ⟨hjl,hji⟩ := mem_Ico.mp hj
      exact ih j hji (mem_Ico.mpr ⟨hjl,hji.trans hn⟩)
    have hf := freeAbove w hl hb hk past usedAll hs
    have hne : delta x i ≠ (b : ℤ) := fun he => ha (.inr ⟨i,hn,he⟩)
    unfold upLen
    unfold delta at hne
    by_contra! hbad
    rcases w.block i (x i+b) (by omega) (.inl ⟨by omega,by omega⟩)
      with ⟨j,hj,he⟩|he|⟨j,hj,he⟩
    · exact hf j hj he
    · exact ha (.inl (by omega))
    · exact ha (.inr ⟨j,by omega,by omega⟩)

/-- A finite forcing condition for positive differences. -/
lemma forcedPositive (w : Rule x d) {l k b : ℕ} (hb : 1 ≤ b) (hk : tri b < k)
    (past : ∀ j < l, x l + tri b < x j) (floor : x l ≤ k+1)
    (usedAll : ∀ h : ℕ, 1 ≤ h → h ≤ k → used x d l (-(h : ℤ))) :
    used x d (l+b+1) (b : ℤ) := by
  by_contra ha
  have hu := noLongRise w hb hk past usedAll ha
  have hr := (smallRises w hb hu).1
  have hc := stretchCount w (show l ≤ l+b+1 by omega)
  have := (stretchBound w (show l ≤ l+b+1 by omega) hb usedAll hu).2.2
  have hdrop := Nat.mul_le_mul_right (k+1) (show 2 ≤ (dropping x l (l+b+1)).card by omega)
  have := triPrev hb
  omega

theorem largeSeed (w : Rule x d) (hd : 0 ≤ d) {k b : ℕ} (hb : 1 ≤ b)
    (hk : tri b < k) (lo : tri k < x 0) (hi : x 0 ≤ tri (k+1)) :
    used x d (k+b+1) (b : ℤ) := by
  obtain ⟨he,hinit⟩ := initial w hd lo
  apply forcedPositive w hb hk
  · intro j hj
    have hn := hinit (k-1) (by omega)
    rw [Nat.sub_add_cancel (show 1 ≤ k by omega)] at hn
    have hh := decreases (x:=x) (k:=k-1) (fun i hi => hinit i (by omega)) j (by omega)
    omega
  · rw [triStep] at hi
    omega
  · intro h hp hl
    have hf := hinit (h-1) (by omega)
    exact .inr ⟨h-1, by omega, by unfold delta; omega⟩

theorem concreteLarge (a : ℕ) (d : ℤ) (b : ℕ) (hd : 0 ≤ d) (hb : 1 ≤ b)
    (ha : tri (tri b+1) < a) :
    ∃ k : ℕ, tri k < a ∧ a ≤ tri (k+1) ∧
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ k+b+2 ∧ dSeq a d j = (b : ℤ) := by
  obtain ⟨k,hk,hlo,hhi⟩ := chooseStart ha
  refine ⟨k,hlo,hhi,?_⟩
  rcases largeSeed (rule a d) hd hb hk hlo hhi with hs|⟨i,hi,he⟩
  · exact ⟨1,by omega,by omega,(indexD a d 0).trans hs.symm⟩
  · exact ⟨i+2,by omega,by omega,(deltaD a d i).trans he⟩
end


end
end KWalk

open KWalk

theorem OMA.solution : OMA.R_oeis_a257879_R1_H2_R1.H2 := by
  intro a d b hd hb
  dsimp only
  intro ha
  have ht (n : ℕ) : n*(n+1)/2 = tri n := by
    have := triDouble n
    omega
  rw [ht,ht] at ha
  obtain ⟨k,hk,_,j,hj,hjb,he⟩ := concreteLarge a d b hd (by omega) ha
  have hsqrt : k ≤ Nat.sqrt (2*a) := by
    rw [Nat.le_sqrt]
    nlinarith [triDouble k]
  exact ⟨j,hj,by omega,he⟩
