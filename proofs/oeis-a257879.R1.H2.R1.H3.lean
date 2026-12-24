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

section
variable {x y : ℕ → ℕ} {d e : ℤ}

lemma landPositive (a : ℕ) (d : ℤ) (i : ℕ) : 1 ≤ xTerm a d (i+1) := by
  obtain ⟨v,f,hs,_,_,hv,_⟩ := step_spec (state a d i).1 (state a d i).2
  have he : state a d (i+1) = (v :: (state a d i).1, f :: (state a d i).2) := hs
  unfold xTerm
  rw [he]
  exact hv

lemma neitherBetter (w : Rule x d) (v : Rule y e) {i : ℕ}
    (prev : ∀ j ≤ i, x j = y j) (hp : 1 ≤ y (i+1)) (hseed : delta y i ≠ d) :
    ¬((x i < x (i+1) ∧ y (i+1) < x (i+1)) ∨
      (x (i+1) < y (i+1) ∧ y (i+1) < x i)) := by
  intro hb
  rcases w.block i (y (i+1)) hp hb with ⟨j,hj,he⟩|he|⟨j,hj,he⟩
  · have := v.inj ((prev j hj).symm.trans he)
    omega
  · rw [prev i le_rfl] at he
    exact hseed he
  · unfold delta at he
    rw [prev i le_rfl,prev j hj.le,prev (j+1) hj] at he
    have := v.dif (show delta y j = delta y i from he)
    omega

lemma seedStability (w : Rule x 0) (v : Rule y d) (start : x 0 = y 0)
    (px : ∀ i, 1 ≤ x (i+1)) (py : ∀ i, 1 ≤ y (i+1)) {n : ℕ}
    (unused : ∀ i < n, delta x i ≠ d) : ∀ i ≤ n, x i = y i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    cases i with
    | zero => exact start
    | succ i =>
      have prev : ∀ j ≤ i, x j = y j := fun j hj => ih j (by omega) (by omega)
      have hd : delta y i ≠ 0 := by
        have := v.inj.ne (show i ≠ i+1 by omega)
        unfold delta
        omega
      have h₁ := neitherBetter w v prev (py i) hd
      have h₂ := neitherBetter v w (fun j hj => (prev j hj).symm) (px i) (unused i hi)
      have := prev i le_rfl
      have := v.inj.ne (show i ≠ i+1 by omega)
      have := w.inj.ne (show i ≠ i+1 by omega)
      omega

/-- Only the positive differences of a reference run can change its prefix. -/
theorem copySeed (a : ℕ) (d : ℤ) (n : ℕ)
    (hu : ∀ i < n, delta (xTerm a 0) i ≠ d) :
    ∀ i ≤ n, xTerm a 0 i = xTerm a d i :=
  seedStability (rule a 0) (rule a d) rfl (landPositive a 0) (landPositive a d) hu

lemma trimSeeds (a b n N : ℕ) (hb : 1 ≤ b) (hn : n ≤ N)
    (base : used (xTerm a 0) 0 n (b : ℤ))
    (other : ∀ i < n, 0 < delta (xTerm a 0) i →
      used (xTerm a (delta (xTerm a 0) i)) (delta (xTerm a 0) i) N (b : ℤ)) :
    ∀ d : ℤ, 0 ≤ d → used (xTerm a d) d N (b : ℤ) := by
  intro d hd
  by_cases hu : ∀ i < n, delta (xTerm a 0) i ≠ d
  · have he := copySeed a d n hu
    rcases base with h0|⟨i,hi,ef⟩
    · omega
    · refine .inr ⟨i,by omega,?_⟩
      unfold delta at ef ⊢
      rw [he (i+1) hi,he i hi.le] at ef
      exact ef
  · push Not at hu
    obtain ⟨i,hi,rfl⟩ := hu
    have := (rule a 0).seed i
    exact other i hi (by omega)
end

section
/-- A finite certificate uses one bit per occupied position and one per
signed difference translated by L. Bit zero of the position mask is reserved. -/
structure Tape where
  pos : ℕ
  seen : ℕ
  gaps : ℕ

def seedTape (L a d : ℕ) : Tape := ⟨a, 1 ||| (1 <<< a), 1 <<< (L+d)⟩

def paint (L : ℕ) (s : Tape) (v : ℕ) : Tape :=
  ⟨v, s.seen ||| (1 <<< v), s.gaps ||| (1 <<< (L-s.pos+v))⟩

def blocks (L : ℕ) (s : Tape) : ℕ := s.seen ||| (s.gaps >>> (L-s.pos))

structure Tracks (x : ℕ → ℕ) (d : ℤ) (L i : ℕ) (s : Tape) : Prop where
  atPos : s.pos = x i
  zeroBit : s.seen.testBit 0 = true
  seen : ∀ u : ℕ, 1 ≤ u → (s.seen.testBit u = true ↔ ∃ j ≤ i, x j = u)
  gaps : ∀ u : ℕ, s.gaps.testBit u = true ↔ used x d i ((u:ℤ)-L)

lemma startTracks (L a d : ℕ) : Tracks (xTerm a d) d L 0 (seedTape L a d) := by
  refine ⟨rfl,?_,?_,?_⟩
  · simp only [seedTape,Nat.testBit_or,Nat.testBit_one_zero,Bool.true_or]
  · intro u hu
    have hz : (1:ℕ).testBit u = false := by
      exact Nat.testBit_eq_false_of_lt
        (by simp; omega)
    simp [seedTape, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, hz]
    rfl
  · intro u
    simp [seedTape,Nat.one_shiftLeft,Nat.testBit_two_pow,used]
    omega

variable {x : ℕ → ℕ} {d : ℤ} {L i : ℕ} {s : Tape}

lemma usedSucc (u : ℤ) : used x d (i+1) u ↔ used x d i u ∨ delta x i = u := by
  constructor
  · rintro (he|⟨j,hj,he⟩)
    · exact .inl (.inl he)
    · by_cases h : j=i
      · exact .inr (h ▸ he)
      · exact .inl (.inr ⟨j,by omega,he⟩)
  · rintro (hu|he)
    · exact usedMono (by omega) hu
    · exact .inr ⟨i,by omega,he⟩

lemma paintTracks (t : Tracks x d L i s) (hL : s.pos ≤ L) :
    Tracks x d L (i+1) (paint L s (x (i+1))) := by
  refine ⟨rfl,?_,?_,?_⟩
  · simp only [paint,Nat.testBit_or,t.zeroBit,Bool.true_or]
  · intro u hu
    simp only [paint,Nat.testBit_or,Bool.or_eq_true,Nat.one_shiftLeft,
      Nat.testBit_two_pow, decide_eq_true_eq,t.seen u hu]
    constructor
    · rintro (⟨j,hj,he⟩|he)
      · exact ⟨j,by omega,he⟩
      · exact ⟨i+1,le_rfl,he⟩
    · rintro ⟨j,hj,he⟩
      by_cases h : j=i+1
      · exact .inr (h ▸ he)
      · exact .inl ⟨j,by omega,he⟩
  · intro u
    simp only [paint,Nat.testBit_or,Bool.or_eq_true,Nat.one_shiftLeft,
      Nat.testBit_two_pow,decide_eq_true_eq,t.gaps,usedSucc]
    refine or_congr Iff.rfl ?_
    have := t.atPos
    unfold delta
    omega

lemma blocksIff (t : Tracks x d L i s) (hL : s.pos ≤ L) (u : ℕ) (hu : 1 ≤ u) :
    (blocks L s).testBit u = true ↔
      (∃ j ≤ i, x j = u) ∨ used x d i ((u:ℤ)-x i) := by
  simp only [blocks,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftRight,t.seen u hu,t.gaps]
  rw [show ((L-s.pos+u:ℕ):ℤ)-L = (u:ℤ)-x i by have := t.atPos; omega]

def filled (B l len : ℕ) : Bool :=
  ((B >>> l) &&& ((1 <<< len)-1)) == ((1 <<< len)-1)

lemma bit_of_filled {B l len j : ℕ} (h : filled B l len) (hl : l ≤ j) (hu : j < l+len) :
    B.testBit j = true := by
  unfold filled at h
  have he := congrArg (fun v : ℕ => v.testBit (j-l)) (eq_of_beq h)
  simp only [Nat.one_shiftLeft,Nat.testBit_and,Nat.testBit_shiftRight,
    Nat.testBit_two_pow_sub_one,Nat.add_sub_of_le hl,
    decide_eq_true (show j-l < len by omega),Bool.and_true] at he
  exact he
end

section
/-- Choose the highest free bit below x, or the first free bit. -/
def propose (B x : ℕ) : ℕ :=
  let m := (1 <<< x)-1
  let v := (B &&& m) ^^^ m
  if v == 0 then Nat.log2 (B ^^^ (B+1)) else Nat.log2 v

/-- Output the mask of positive differences as soon as the first H are covered.
Zero is a failure result, including on exhaustion of the time budget. -/
def traceBits (L H : ℕ) (s : Tape) (fuel : ℕ) : ℕ :=
  let p := s.gaps >>> (L+1)
  if filled p 0 H then p
  else match fuel with
  | 0 => 0
  | n+1 =>
    let v := propose (blocks L s) s.pos
    if s.pos ≤ L then traceBits L H (paint L s v) n else 0
end

section
variable {x : ℕ → ℕ} {d : ℤ} {L i : ℕ} {s : Tape}

section
lemma bitCarry (b : ℕ) : b ^^^ (b+1) ≠ 0 := by
  intro h
  have he := congrArg (fun x : ℕ => x.testBit 0) h
  simp at he
  omega

lemma gapMin (b : ℕ) :
    b.testBit (b ^^^ (b+1)).log2 = false ∧
    ∀ j < (b ^^^ (b+1)).log2, b.testBit j = true := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    rcases Nat.mod_two_eq_zero_or_one b with he|ho
    · have hq : (b ^^^ (b+1)) / 2 = 0 := by
        rw [Nat.xor_div_two,show (b+1)/2 = b/2 by omega,Nat.xor_self]
      have := bitCarry b
      rw [show b ^^^ (b+1) = 1 by omega,show (1:ℕ).log2 = 0 by decide]
      exact ⟨Nat.mod_two_eq_zero_iff_testBit_zero.mp he,fun j hj => by omega⟩
    · have hq : (b ^^^ (b+1)) >>> 1 = b/2 ^^^ (b/2+1) := by
        rw [Nat.shiftRight_eq_div_pow,pow_one,Nat.xor_div_two,show (b+1)/2 = b/2+1 by omega]
      have hne : (b ^^^ (b+1)) >>> 1 ≠ 0 := hq ▸ bitCarry (b/2)
      rw [Nat.log2_eq_succ_log2_shiftRight hne,hq,Nat.testBit_succ]
      have hr := ih (b/2) (by omega)
      refine ⟨hr.1,?_⟩
      rintro (_|j) hj
      · exact Nat.mod_two_eq_one_iff_testBit_zero.mp ho
      · rw [Nat.testBit_succ]
        exact hr.2 j (Nat.succ_lt_succ_iff.mp hj)

lemma maskLower (b x j : ℕ) :
    ((b &&& ((1 <<< x)-1)) ^^^ ((1 <<< x)-1)).testBit j = true ↔
      j < x ∧ b.testBit j = false := by
  simp only [Nat.one_shiftLeft,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_two_pow_sub_one]
  by_cases h : j < x <;> cases ht : b.testBit j <;> simp [h]
end

section
lemma proposeSpec (b x : ℕ) :
    let v := propose b x
    b.testBit v = false ∧
    ∀ j, ((v < x ∧ v < j ∧ j < x) ∨ (x ≤ v ∧ j < v)) → b.testBit j = true := by
  let c := (b &&& ((1 <<< x)-1)) ^^^ ((1 <<< x)-1)
  have hc : ∀ j, c.testBit j = true ↔ j < x ∧ b.testBit j = false :=
    maskLower b x
  by_cases hz : c = 0
  · have eq : propose b x = (b ^^^ (b+1)).log2 := by
      unfold propose
      simp only [← show c = (b &&& ((1 <<< x)-1)) ^^^ ((1 <<< x)-1) from rfl, hz,
        beq_self_eq_true, if_true]
    rw [eq]
    obtain ⟨hb,hl⟩ := gapMin b
    have hu : x ≤ (b ^^^ (b+1)).log2 := by
      by_contra! h
      have := (hc _).mpr ⟨h,hb⟩
      simp [hz] at this
    exact ⟨hb, fun j hj => hl _ (by omega)⟩
  · have eq : propose b x = c.log2 := by
      change (if c == 0 then _ else _) = _
      rw [if_neg (by simpa only [beq_iff_eq])]
    rw [eq]
    obtain ⟨hl,hb⟩ := (hc _).mp (Nat.testBit_log2 hz)
    refine ⟨hb,?_⟩
    intro j hj
    by_contra! h
    have he := (hc j).mpr ⟨by omega,by simpa using h⟩
    have hlt : c < 2 ^ j := (Nat.log2_lt hz).mp (by omega)
    rw [Nat.testBit_eq_false_of_lt hlt] at he
    contradiction

variable {x : ℕ → ℕ} {d : ℤ} {L i : ℕ} {s : Tape}

lemma choiceRight (w : Rule x d) (hp : ∀ i, 1 ≤ x (i+1))
    (t : Tracks x d L i s) (hL : s.pos ≤ L) (hz : s.seen.testBit 0 = true) :
    propose (blocks L s) s.pos = x (i+1) := by
  let v := propose (blocks L s) s.pos
  have hx := t.atPos
  obtain ⟨hb,hf⟩ := proposeSpec (blocks L s) s.pos
  have hv : 1 ≤ v := by
    by_contra! h
    have he : v = 0 := by omega
    change (blocks L s).testBit v = false at hb
    rw [he] at hb
    simp only [blocks,Nat.testBit_or,hz,Bool.true_or] at hb
    contradiction
  have hpx := hp i
  have hne' := w.inj.ne (show i ≠ i+1 by omega)
  have he : ¬ (blocks L s).testBit (x (i+1)) = true := by
    rw [blocksIff t hL _ hpx]
    rintro (⟨j,hj,h⟩|h)
    · have := w.inj h
      omega
    · exact noRepeat w i h
  have hbad : ¬ ((x i < x (i+1) ∧ v < x (i+1)) ∨ (x (i+1) < v ∧ v < x i)) := by
    intro ht
    have := (blocksIff t hL v hv).mpr (w.block i v hv ht)
    exact Bool.false_ne_true (hb.symm.trans this)
  have hnv : v ≠ x i := by
    intro h
    have hc := (blocksIff t hL v hv).mpr (.inl ⟨i,le_rfl,h.symm⟩)
    exact Bool.false_ne_true (hb.symm.trans hc)
  change v = x (i+1)
  by_contra hn
  apply he
  apply hf
  change v < s.pos ∧ v < x (i+1) ∧ x (i+1) < s.pos ∨ s.pos ≤ v ∧ x (i+1) < v
  omega
end

def TraceOK (x : ℕ → ℕ) (d : ℤ) (i N H p : ℕ) : Prop :=
  ∃ k ≤ i+N, (∀ b : ℕ, 1 ≤ b → b ≤ H → used x d k (b : ℤ)) ∧
    ∀ j : ℕ, p.testBit j = true ↔ used x d k ((j : ℤ)+1)

lemma traceCorrect (w : Rule x d) (hp : ∀ i, 1 ≤ x (i+1)) (t : Tracks x d L i s)
    (H N : ℕ) (hn : traceBits L H s N ≠ 0) : TraceOK x d i N H (traceBits L H s N) := by
  have good (j : ℕ) (s' : Tape) (u : Tracks x d L j s') (n : ℕ)
      (hf : filled (s'.gaps >>> (L+1)) 0 H) :
      TraceOK x d j n H (s'.gaps >>> (L+1)) := by
    have he (r : ℕ) : (s'.gaps >>> (L+1)).testBit r = true ↔ used x d j ((r:ℤ)+1) := by
      rw [Nat.testBit_shiftRight,u.gaps,show ((L+1+r:ℕ):ℤ)-L=(r:ℤ)+1 by omega]
    refine ⟨j,by omega,?_,he⟩
    intro b hb hle
    rw [show (b:ℤ)=((b-1:ℕ):ℤ)+1 by omega,← he]
    exact bit_of_filled hf (by omega) (by omega)
  induction N generalizing s i with
  | zero =>
    rw [traceBits] at hn ⊢
    split
    · exact good i s t _ (by assumption)
    · simp_all
  | succ N ih =>
    rw [traceBits] at hn ⊢
    simp only at hn ⊢
    split
    · exact good i s t _ (by assumption)
    · rename_i h
      rw [if_neg h] at hn
      split
      · rename_i hv
        rw [if_pos hv] at hn
        have hL : s.pos ≤ L := hv
        have he := choiceRight w hp t hL t.zeroBit
        rw [he] at hn ⊢
        have := ih (paintTracks t hL) hn
        obtain ⟨k,hk,hcov,hbits⟩ := this
        exact ⟨k,by omega,hcov,hbits⟩
      · simp_all
end

section
lemma triMono : Monotone tri := monotone_nat_of_le_succ (by
  intro b
  rw [triStep]
  omega)
end

section
def tag (L : ℕ) (s : Tape) (d : ℕ) : Tape :=
  ⟨s.pos,s.seen,s.gaps ||| (1 <<< (L+d))⟩

def bare (a : ℕ) : Tape := ⟨a,1 ||| (1 <<< a),0⟩

def forked (L H : ℕ) (s : Tape) (fuel : ℕ) : Bool :=
  let t := tag L s 0
  if filled (t.gaps >>> (L+1)) 0 H then true
  else match fuel with
  | 0 => false
  | n+1 =>
    let v := propose (blocks L t) s.pos
    decide (s.pos ≤ L) &&
      (if s.pos < v then traceBits L H (tag L s (v-s.pos)) (n+1) != 0 else true) &&
      forked L H (paint L s v) n

def proveSeeds (a H N : ℕ) := forked (max a (2*N+1)) H (bare a) N

def manySeeds (a k H N : ℕ) := (List.range k).all (fun i => proveSeeds (a+i) H N)

variable {x y : ℕ → ℕ} {d : ℕ} {L i : ℕ} {s : Tape}

lemma tagPaint (L : ℕ) (s : Tape) (d v : ℕ) :
    tag L (paint L s v) d = paint L (tag L s d) v := by
  simp only [tag,paint,Nat.or_right_comm]

lemma sameNext (w : Rule x 0) (v : Rule y (d:ℤ))
    (prev : ∀ j ≤ i, x j = y j) (px : 1 ≤ x (i+1)) (py : 1 ≤ y (i+1))
    (hn : delta x i ≠ (d:ℤ)) : x (i+1) = y (i+1) := by
  have hd : delta y i ≠ 0 := by
    have := v.inj.ne (show i ≠ i+1 by omega)
    unfold delta
    omega
  have h₁ := neitherBetter w v prev py hd
  have h₂ := neitherBetter v w (fun j hj => (prev j hj).symm) px hn
  have := prev i le_rfl
  have := v.inj.ne (show i ≠ i+1 by omega)
  have := w.inj.ne (show i ≠ i+1 by omega)
  omega

lemma ready {b H N : ℕ} (t : Tracks x 0 L i (tag L s 0))
    (hf : filled ((tag L s 0).gaps >>> (L+1)) 0 H = true)
    (prev : ∀ j ≤ i, x j = y j) (hb : 1 ≤ b) (hle : b ≤ H) :
    used y d (i+N) (b:ℤ) := by
  have ht := bit_of_filled hf (j:=b-1) (by omega) (by omega)
  rw [Nat.testBit_shiftRight,t.gaps,show ((L+1+(b-1):ℕ):ℤ)-L=(b:ℤ) by omega] at ht
  rcases ht with he|⟨j,hj,he⟩
  · omega
  · refine .inr ⟨j,by omega,?_⟩
    unfold delta at *
    rw [prev (j+1) hj,prev j hj.le] at he
    exact he

theorem forkCorrect (w : Rule x 0) (v : Rule y (d:ℤ))
    (px : ∀ j, 1 ≤ x (j+1)) (py : ∀ j, 1 ≤ y (j+1))
    (prev : ∀ j ≤ i, x j = y j)
    (t : Tracks x 0 L i (tag L s 0)) (u : Tracks y d L i (tag L s d))
    {H N b : ℕ} (hb : 1 ≤ b) (hle : b ≤ H) (hc : forked L H s N = true) :
    used y d (i+N) (b:ℤ) := by
  induction N generalizing s i with
  | zero =>
    rw [forked] at hc
    split at hc
    · exact ready t (by assumption) prev hb hle
    · contradiction
  | succ N ih =>
    rw [forked] at hc
    simp only at hc
    split at hc
    · exact ready t (by assumption) prev hb hle
    · simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨hlegal,hcase⟩,hnext⟩ := hc
      have hL := of_decide_eq_true hlegal
      have hv := choiceRight w px t hL t.zeroBit
      change propose (blocks L (tag L s 0)) s.pos = x (i+1) at hv
      rw [hv] at hcase hnext
      by_cases he : delta x i = (d:ℤ)
      · have hx : s.pos = x i := t.atPos
        have hn := w.inj.ne (show i ≠ i+1 by omega)
        unfold delta at he
        rw [if_pos (show s.pos < x (i+1) by omega),
          show x (i+1)-s.pos = d by omega] at hcase
        have hu := traceCorrect v py u H (N+1) (bne_iff_ne.mp hcase)
        obtain ⟨k,hk,hcov,_⟩ := hu
        exact usedMono hk (hcov b hb hle)
      · have hh := sameNext w v prev (px i) (py i) he
        have prev' : ∀ j ≤ i+1, x j = y j := by
          intro j hj
          rcases lt_or_eq_of_le hj with hl|rfl
          · exact prev j (by omega)
          · exact hh
        have ht : Tracks x 0 L (i+1) (tag L (paint L s (x (i+1))) 0) := by
          rw [tagPaint]
          exact paintTracks t hL
        have hu : Tracks y d L (i+1) (tag L (paint L s (x (i+1))) d) := by
          rw [hh,tagPaint]
          exact paintTracks u hL
        rw [show i+(N+1) = i+1+N by omega]
        exact ih prev' ht hu hnext

lemma allSeeds {a H N b : ℕ} (hc : proveSeeds a H N = true)
    (hb : 1 ≤ b) (hle : b ≤ H) (d : ℤ) (hd : 0 ≤ d) :
    used (xTerm a d) d N (b:ℤ) := by
  lift d to ℕ using hd
  let L := max a (2*N+1)
  have st (e : ℕ) : Tracks (xTerm a e) e L 0 (tag L (bare a) e) := by
    rw [show tag L (bare a) e = seedTape L a e by simp [tag,bare,seedTape]]
    exact startTracks _ _ _
  have prev : ∀ j ≤ 0, xTerm a 0 j = xTerm a d j := by
    intro j hj
    have : j = 0 := by omega
    rw [this]
    rfl
  have := forkCorrect (rule a 0) (rule a d) (landPositive a 0) (landPositive a d)
    prev (st 0) (st d) hb hle hc
  rwa [zero_add] at this
end

section
/-- The mask of visited points relative to the bottom of k initial falls. -/
def pile : ℕ → ℕ
  | 0 => 1
  | k+1 => 1 ||| (pile k <<< (k+1))

lemma oneBit (i : ℕ) : (1:ℕ).testBit i = true ↔ i = 0 := by
  have he := Nat.testBit_two_pow (n:=0) (m:=i)
  rw [pow_zero] at he
  rw [he,decide_eq_true_eq,eq_comm]

lemma pileBit (k i : ℕ) : (pile k).testBit i = true ↔ ∃ j ≤ k, i + tri j = tri k := by
  induction k generalizing i with
  | zero => simp [pile,oneBit]
  | succ k ih =>
    rw [pile,Nat.testBit_or,Bool.or_eq_true,oneBit,Nat.testBit_shiftLeft,
      Bool.and_eq_true,decide_eq_true_eq,ih,triStep]
    constructor
    · rintro (he|⟨hl,j,hj,h⟩)
      · exact ⟨k+1,le_rfl,by rw [triStep];omega⟩
      · exact ⟨j,by omega,by omega⟩
    · rintro ⟨j,hj,h⟩
      by_cases he : j=k+1
      · subst j
        rw [triStep] at h
        left; omega
      · have hl : j ≤ k := by omega
        have := triMono hl
        exact .inr ⟨by omega,j,hl,by omega⟩

def entry (L k r : ℕ) : Tape :=
  ⟨r,1 ||| (pile k <<< r),((1 <<< k)-1) <<< (L-k)⟩

lemma onDescent (d : ℕ) {k r j : ℕ} (hr : 1 ≤ r) (hj : j ≤ k) :
    xTerm (tri k+r) d j + tri j = tri k + r :=
  (initial (rule (tri k+r) d) (by omega) (k:=j)
    (show tri j < tri k+r by have := triMono hj; omega)).1

lemma entryTracks (d : ℕ) {L k r : ℕ} (hr : 1 ≤ r) (hl : k ≤ L) :
    Tracks (xTerm (tri k+r) d) d L k (tag L (entry L k r) d) := by
  have h0 := onDescent d hr (le_refl k)
  refine ⟨show r = xTerm (tri k+r) d k by omega,?_,?_,?_⟩
  · simp only [tag,entry,Nat.testBit_or,Nat.testBit_one_zero,Bool.true_or]
  · intro u hu
    simp only [tag,entry,Nat.testBit_or,Bool.or_eq_true,oneBit,
      Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,pileBit]
    constructor
    · rintro (h|⟨hv,j,hj,he⟩)
      · omega
      · have := onDescent d hr hj
        exact ⟨j,hj,by omega⟩
    · rintro ⟨j,hj,he⟩
      have := onDescent d hr hj
      have := triMono hj
      exact .inr ⟨by omega,j,hj,by omega⟩
  · intro u
    simp only [tag,entry,Nat.testBit_or,Bool.or_eq_true,
      Nat.one_shiftLeft,Nat.testBit_two_pow,Nat.testBit_shiftLeft,
      Nat.testBit_two_pow_sub_one,Bool.and_eq_true,decide_eq_true_eq]
    have hn (j : ℕ) (hj : j < k) : delta (xTerm (tri k+r) d) j = -((j:ℤ)+1) := by
      have := onDescent d hr hj.le
      have hh := onDescent d hr (show j+1 ≤ k by omega)
      rw [triStep] at hh
      unfold delta
      omega
    constructor
    · rintro (⟨h1,h2⟩|he)
      · refine .inr ⟨L-u-1,by omega,?_⟩
        rw [hn _ (by omega)]
        omega
      · exact .inl (by omega)
    · rintro (he|⟨j,hj,he⟩)
      · right;omega
      · rw [hn j hj] at he
        left;omega

def layer (H L N k : ℕ) : Bool :=
  (List.range (k+1)).all (fun i => forked L H (entry L k (i+1)) N)

def layers (H L N l count : ℕ) : Bool :=
  (List.range count).all (fun i => layer H L N (l+i))

lemma getLayer {H L N l count k : ℕ} (hc : layers H L N l count = true)
    (hl : l ≤ k) (hu : k < l+count) : layer H L N k = true := by
  simp only [layers,List.all_eq_true,List.mem_range] at hc
  have := hc (k-l) (by omega)
  rwa [Nat.add_sub_of_le hl] at this

lemma layerOk {H L N k : ℕ} (hc : layer H L N k = true) (hk : k ≤ L)
    {r b : ℕ} (hr : 1 ≤ r) (hrk : r ≤ k+1) (hb : 1 ≤ b) (hle : b ≤ H)
    (d : ℤ) (hd : 0 ≤ d) :
    used (xTerm (tri k+r) d) d (k+N) (b:ℤ) := by
  lift d to ℕ using hd
  simp only [layer,List.all_eq_true,List.mem_range] at hc
  have htest := hc (r-1) (by omega)
  rw [Nat.sub_add_cancel hr] at htest
  have prev : ∀ i ≤ k, xTerm (tri k+r) 0 i = xTerm (tri k+r) d i := by
    intro i hi
    have hz := onDescent 0 hr hi
    rw [Nat.cast_zero] at hz
    have := onDescent d hr hi
    omega
  exact forkCorrect (rule _ 0) (rule _ d) (landPositive _ 0) (landPositive _ d)
    prev (entryTracks 0 hr hk) (entryTracks d hr hk) hb hle htest
end

section
theorem combined {H L N : ℕ} (hL : tri H ≤ L) (hz : proveSeeds 0 H N = true)
    (test : ∀ k ≤ tri H, layer H L N k = true)
    (a : ℕ) (d : ℤ) (hd : 0 ≤ d) (b : ℕ) (hb : 1 ≤ b) (hle : b ≤ H) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ max (N+tri H+1) (Nat.sqrt (2*a)+b+2) ∧ dSeq a d j = (b : ℤ) := by
  by_cases ha : a = 0
  · subst a
    rcases allSeeds hz hb hle d hd with hs | ⟨i,hi,he⟩
    · exact ⟨1,by omega,by omega,(indexD 0 d 0).trans hs.symm⟩
    · exact ⟨i+2,by omega,by omega,(deltaD 0 d i).trans he⟩
  have hp : tri 0 < a := by rw [tri0];omega
  obtain ⟨k,_,hk,hk'⟩ := chooseStart hp
  rcases le_or_gt k (tri H) with hl|hl
  · rw [triStep] at hk'
    have huse : used (xTerm a d) d (k+N) (b:ℤ) := by
      have hh := layerOk (test k hl) (hl.trans hL)
        (r:=a-tri k) (by omega) (by omega) hb hle d hd
      rwa [Nat.add_sub_of_le hk.le] at hh
    rcases huse with hs | ⟨i,hi,he⟩
    · exact ⟨1,by omega,by omega,(indexD a d 0).trans hs.symm⟩
    · exact ⟨i+2,by omega,by omega,(deltaD a d i).trans he⟩
  · have hs := largeSeed (rule a d) hd hb ((triMono hle).trans_lt hl) hk hk'
    have hsqrt : k ≤ Nat.sqrt (2*a) := by
      rw [Nat.le_sqrt]
      nlinarith [triDouble k]
    rcases hs with he | ⟨i,hi,he⟩
    · exact ⟨1,by omega,by omega,(indexD a d 0).trans he.symm⟩
    · exact ⟨i+2,by omega,by omega,(deltaD a d i).trans he⟩
end

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
lemma checkZero : proveSeeds 0 12 28 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
lemma checkAt0 : layers 12 96 28 0 14 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
lemma checkAt14 : layers 12 96 28 14 6 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
lemma checkAt20 : layers 12 96 28 20 4 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
lemma checkAt24 : layers 12 96 28 24 4 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
lemma checkAt28 : layers 12 96 28 28 3 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
lemma checkAt31 : layers 12 96 28 31 3 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
lemma checkAt34 : layers 12 96 28 34 2 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
lemma checkAt36 : layers 12 96 28 36 2 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
lemma checkAt38 : layers 12 96 28 38 2 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
lemma checkAt40 : layers 12 96 28 40 2 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
lemma checkAt42 : layers 12 96 28 42 2 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
lemma checkAt44 : layers 12 96 28 44 2 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
lemma checkAt46 : layers 12 96 28 46 2 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
lemma checkAt48 : layers 12 96 28 48 2 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
lemma checkAt50 : layers 12 96 28 50 2 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
lemma checkAt52 : layers 12 96 28 52 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
lemma checkAt53 : layers 12 96 28 53 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
lemma checkAt54 : layers 12 96 28 54 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
lemma checkAt55 : layers 12 96 28 55 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
lemma checkAt56 : layers 12 96 28 56 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
lemma checkAt57 : layers 12 96 28 57 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
lemma checkAt58 : layers 12 96 28 58 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
lemma checkAt59 : layers 12 96 28 59 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
lemma checkAt60 : layers 12 96 28 60 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
lemma checkAt61 : layers 12 96 28 61 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
lemma checkAt62 : layers 12 96 28 62 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
lemma checkAt63 : layers 12 96 28 63 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
lemma checkAt64 : layers 12 96 28 64 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
lemma checkAt65 : layers 12 96 28 65 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
lemma checkAt66 : layers 12 96 28 66 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
lemma checkAt67 : layers 12 96 28 67 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
lemma checkAt68 : layers 12 96 28 68 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
lemma checkAt69 : layers 12 96 28 69 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
lemma checkAt70 : layers 12 96 28 70 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
lemma checkAt71 : layers 12 96 28 71 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
lemma checkAt72 : layers 12 96 28 72 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
lemma checkAt73 : layers 12 96 28 73 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
lemma checkAt74 : layers 12 96 28 74 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
lemma checkAt75 : layers 12 96 28 75 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
lemma checkAt76 : layers 12 96 28 76 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
lemma checkAt77 : layers 12 96 28 77 1 = true := by decide +kernel

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
lemma checkAt78 : layers 12 96 28 78 1 = true := by decide +kernel

lemma checkedLayers (k : ℕ) (hk : k ≤ tri 12) : layer 12 96 28 k = true := by
  have ht := triDouble 12
  have hm : k ≤ 78 := by omega
  by_cases h0 : k < 14
  · exact getLayer checkAt0 (by omega) (by omega)
  by_cases h14 : k < 20
  · exact getLayer checkAt14 (by omega) (by omega)
  by_cases h20 : k < 24
  · exact getLayer checkAt20 (by omega) (by omega)
  by_cases h24 : k < 28
  · exact getLayer checkAt24 (by omega) (by omega)
  by_cases h28 : k < 31
  · exact getLayer checkAt28 (by omega) (by omega)
  by_cases h31 : k < 34
  · exact getLayer checkAt31 (by omega) (by omega)
  by_cases h34 : k < 36
  · exact getLayer checkAt34 (by omega) (by omega)
  by_cases h36 : k < 38
  · exact getLayer checkAt36 (by omega) (by omega)
  by_cases h38 : k < 40
  · exact getLayer checkAt38 (by omega) (by omega)
  by_cases h40 : k < 42
  · exact getLayer checkAt40 (by omega) (by omega)
  by_cases h42 : k < 44
  · exact getLayer checkAt42 (by omega) (by omega)
  by_cases h44 : k < 46
  · exact getLayer checkAt44 (by omega) (by omega)
  by_cases h46 : k < 48
  · exact getLayer checkAt46 (by omega) (by omega)
  by_cases h48 : k < 50
  · exact getLayer checkAt48 (by omega) (by omega)
  by_cases h50 : k < 52
  · exact getLayer checkAt50 (by omega) (by omega)
  by_cases h52 : k < 53
  · exact getLayer checkAt52 (by omega) (by omega)
  by_cases h53 : k < 54
  · exact getLayer checkAt53 (by omega) (by omega)
  by_cases h54 : k < 55
  · exact getLayer checkAt54 (by omega) (by omega)
  by_cases h55 : k < 56
  · exact getLayer checkAt55 (by omega) (by omega)
  by_cases h56 : k < 57
  · exact getLayer checkAt56 (by omega) (by omega)
  by_cases h57 : k < 58
  · exact getLayer checkAt57 (by omega) (by omega)
  by_cases h58 : k < 59
  · exact getLayer checkAt58 (by omega) (by omega)
  by_cases h59 : k < 60
  · exact getLayer checkAt59 (by omega) (by omega)
  by_cases h60 : k < 61
  · exact getLayer checkAt60 (by omega) (by omega)
  by_cases h61 : k < 62
  · exact getLayer checkAt61 (by omega) (by omega)
  by_cases h62 : k < 63
  · exact getLayer checkAt62 (by omega) (by omega)
  by_cases h63 : k < 64
  · exact getLayer checkAt63 (by omega) (by omega)
  by_cases h64 : k < 65
  · exact getLayer checkAt64 (by omega) (by omega)
  by_cases h65 : k < 66
  · exact getLayer checkAt65 (by omega) (by omega)
  by_cases h66 : k < 67
  · exact getLayer checkAt66 (by omega) (by omega)
  by_cases h67 : k < 68
  · exact getLayer checkAt67 (by omega) (by omega)
  by_cases h68 : k < 69
  · exact getLayer checkAt68 (by omega) (by omega)
  by_cases h69 : k < 70
  · exact getLayer checkAt69 (by omega) (by omega)
  by_cases h70 : k < 71
  · exact getLayer checkAt70 (by omega) (by omega)
  by_cases h71 : k < 72
  · exact getLayer checkAt71 (by omega) (by omega)
  by_cases h72 : k < 73
  · exact getLayer checkAt72 (by omega) (by omega)
  by_cases h73 : k < 74
  · exact getLayer checkAt73 (by omega) (by omega)
  by_cases h74 : k < 75
  · exact getLayer checkAt74 (by omega) (by omega)
  by_cases h75 : k < 76
  · exact getLayer checkAt75 (by omega) (by omega)
  by_cases h76 : k < 77
  · exact getLayer checkAt76 (by omega) (by omega)
  by_cases h77 : k < 78
  · exact getLayer checkAt77 (by omega) (by omega)
  exact getLayer checkAt78 (by omega) (by omega)

theorem through12 (a : ℕ) (d : ℤ) (hd : 0 ≤ d) (b : ℕ) (hb : 1 ≤ b) (hle : b ≤ 12) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ max 107 (Nat.sqrt (2*a)+b+2) ∧ dSeq a d j = (b : ℤ) := by
  have ht := triDouble 12
  have h := combined (by omega) checkZero checkedLayers a d hd b hb hle
  rwa [show tri 12 = 78 by omega] at h



end
end KWalk

open KWalk

theorem OMA.solution : OMA.R_oeis_a257879_R1_H2_R1.H3 := by
  intro a d b hd hb hle
  exact through12 a d hd b hb hle
