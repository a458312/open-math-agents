import OMAReductions.R_infinitely_many_unique_sums_in_an_infinite_b2_two_set_R1

-- Credit: @a458312
-- Source: https://github.com/alchemist2014/left-to-solve-research/releases/tag/unique-products-and-sums-v3

/-! The two-label case of the reconstruction method used by Jamar Johnson.
Each row supplies a stopping time and a conflicting sum, both checked by the kernel. -/
namespace UniquePairs
open OMA.S_infinitely_many_unique_sums_in_an_infinite_b2_two_set OMA.R_infinitely_many_unique_sums_in_an_infinite_b2_two_set_R1 Finset
noncomputable section
open scoped Classical

def cnt (s : Finset ℕ) (n : ℕ) :=
  (s.filter (fun a => 1 ≤ a ∧ a ≤ n / 2 ∧ n-a ∈ s)).card

def step (E : Finset ℕ) (w : ℕ × Finset ℕ) : ℕ × Finset ℕ :=
  let j := w.1 + 1
  (j, if cnt w.2 j % 2 = (if j ∈ E then 0 else 1) then insert j w.2 else w.2)

def run (E : Finset ℕ) (t : ℕ) := ((step E)^[t] (0,∅)).2

lemma count_agree {s : Finset ℕ} {A : Set ℕ} (h0 : 0 ∈ A) {n : ℕ}
    (hag : ∀ i, i ∈ s ↔ 0 < i ∧ i < n ∧ i ∈ A) :
    r A n = cnt s n + if n ∈ A then 1 else 0 := by
  rw [rep A h0]
  have he : (Icc 1 (n / 2)).filter (fun a => a ∈ A ∧ n-a ∈ A) =
      s.filter (fun a => 1 ≤ a ∧ a ≤ n / 2 ∧ n-a ∈ s) := by
    ext x
    simp only [mem_filter, mem_Icc, hag]
    constructor
    · rintro ⟨⟨hl,hu⟩,ha,hb⟩
      exact ⟨⟨by omega,by omega,ha⟩,hl,hu,by omega,by omega,hb⟩
    · rintro ⟨⟨_,_,ha⟩,hl,hu,_,_,hb⟩
      exact ⟨⟨hl,hu⟩,ha,hb⟩
  rw [he]; rfl

lemma stage_num (E : Finset ℕ) (t : ℕ) : ((step E)^[t] (0,∅)).1 = t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply']; simp only [step,ih]

lemma run_succ (E : Finset ℕ) (t : ℕ) : run E (t+1) =
    if cnt (run E t) (t+1) % 2 = (if t+1 ∈ E then 0 else 1)
      then insert (t+1) (run E t) else run E t := by
  unfold run
  rw [Function.iterate_succ_apply']
  simp only [step,stage_num]

lemma reconstruct {A : Set ℕ} (h0 : 0 ∈ A) (cap : ∀ n : ℕ, r A n ≤ 2)
    (E : Finset ℕ) (t : ℕ) (he : ∀ i, 0 < i → i ≤ t → (i ∈ E ↔ r A i = 1)) :
    ∀ x, x ∈ run E t ↔ 0 < x ∧ x ≤ t ∧ x ∈ A := by
  induction t with
  | zero => intro x; simp [run]; omega
  | succ t ih =>
    specialize ih (fun i hi lt => he i hi (by omega))
    have hc := count_agree h0 (s := run E t) (n := t+1) (by simpa using ih)
    have hbit : cnt (run E t) (t+1) % 2 = (if t+1 ∈ E then 0 else 1) ↔ t+1 ∈ A := by
      have hb := cap (t+1)
      have hr := he (t+1) (by omega) le_rfl
      by_cases hh : t+1 ∈ E
      · rw [if_pos hh]
        have hr' := hr.mp hh
        by_cases ha : t+1 ∈ A <;> simp only [ha, if_true, if_false, iff_true, iff_false] at hc ⊢ <;> omega
      · rw [if_neg hh]
        have hr' := mt hr.mpr hh
        by_cases ha : t+1 ∈ A <;> simp only [ha, if_true, if_false, iff_true, iff_false] at hc ⊢ <;> omega
    intro x
    rw [run_succ, if_congr hbit rfl rfl]
    split
    · rename_i h
      rw [mem_insert, ih]
      by_cases hxt : x = t+1
      · subst x; simp [h]
      · simp only [hxt, false_or, show x ≤ t+1 ↔ x ≤ t by omega]
    · rename_i h
      rw [ih]
      by_cases hxt : x = t+1
      · subst x; simp [h]
      · simp only [show x ≤ t+1 ↔ x ≤ t by omega]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
lemma conflicts (q p : ℕ) (hq : 1 ≤ q) (hl : q < p) (hp : p ≤ 9) (hne : p ≠ 2*q) :
    ∃ t n : ℕ, t ≤ 48 ∧ n ≤ 58 ∧
      2 < cnt (run {q,p} t) n + (if n ∈ run {q,p} t then 1 else 0) := by
  interval_cases p <;> interval_cases q <;> try omega
  · exact ⟨16,17,by decide,by decide,by decide +kernel⟩
  · exact ⟨11,13,by decide,by decide,by decide +kernel⟩
  · exact ⟨4,4,by decide,by decide,by decide +kernel⟩
  · exact ⟨9,12,by decide,by decide,by decide +kernel⟩
  · exact ⟨11,12,by decide,by decide,by decide +kernel⟩
  · exact ⟨15,19,by decide,by decide,by decide +kernel⟩
  · exact ⟨24,27,by decide,by decide,by decide +kernel⟩
  · exact ⟨15,20,by decide,by decide,by decide +kernel⟩
  · exact ⟨6,6,by decide,by decide,by decide +kernel⟩
  · exact ⟨32,34,by decide,by decide,by decide +kernel⟩
  · exact ⟨22,26,by decide,by decide,by decide +kernel⟩
  · exact ⟨25,30,by decide,by decide,by decide +kernel⟩
  · exact ⟨9,10,by decide,by decide,by decide +kernel⟩
  · exact ⟨21,25,by decide,by decide,by decide +kernel⟩
  · exact ⟨23,29,by decide,by decide,by decide +kernel⟩
  · exact ⟨21,28,by decide,by decide,by decide +kernel⟩
  · exact ⟨29,39,by decide,by decide,by decide +kernel⟩
  · exact ⟨32,44,by decide,by decide,by decide +kernel⟩
  · exact ⟨8,8,by decide,by decide,by decide +kernel⟩
  · exact ⟨8,8,by decide,by decide,by decide +kernel⟩
  · exact ⟨21,24,by decide,by decide,by decide +kernel⟩
  · exact ⟨31,41,by decide,by decide,by decide +kernel⟩
  · exact ⟨18,24,by decide,by decide,by decide +kernel⟩
  · exact ⟨37,51,by decide,by decide,by decide +kernel⟩
  · exact ⟨13,14,by decide,by decide,by decide +kernel⟩
  · exact ⟨14,20,by decide,by decide,by decide +kernel⟩
  · exact ⟨48,51,by decide,by decide,by decide +kernel⟩
  · exact ⟨28,36,by decide,by decide,by decide +kernel⟩
  · exact ⟨33,43,by decide,by decide,by decide +kernel⟩
  · exact ⟨33,39,by decide,by decide,by decide +kernel⟩
  · exact ⟨39,53,by decide,by decide,by decide +kernel⟩
  · exact ⟨42,58,by decide,by decide,by decide +kernel⟩

lemma two_labels (q p : ℕ) (hq : 1 ≤ q) (hl : q < p) (hp : p ≤ 9)
    (cop : Nat.Coprime p q)
    (A : Set ℕ) (h0 : 0 ∈ A) (cap : ∀ n : ℕ, r A n ≤ 2)
    (labels : ∀ i : ℕ, 0 < i → (r A i = 1 ↔ i = q ∨ i = p)) : A.Finite := by
  have he (t : ℕ) := reconstruct h0 cap {q,p} t (by
    intro i hi _
    rw [labels i hi,mem_insert,mem_singleton])
  by_cases hh : p = 2*q
  · have hq1 : q=1 := Nat.eq_one_of_dvd_one
      (cop.symm.dvd_of_dvd_mul_right (show q ∣ 1*p by rw [one_mul,hh]; exact dvd_mul_left q 2))
    subst q
    subst p
    have hu : run {1,2*1} 2 = ({1} : Finset ℕ) := by decide +kernel
    apply stalled h0 2
    · intro i hi hr
      have hi' := (labels i (by omega)).mp hr
      omega
    · intro a ha hle
      by_cases hz : a = 0
      · omega
      have hh := (he 2 a).mpr ⟨by omega,hle,ha⟩
      rw [hu,mem_singleton] at hh
      omega
  obtain ⟨t,n,_,_,hover⟩ := conflicts q p hq hl hp hh
  have hu := run_lower h0 (s := run {q,p} t) (fun a ha => ((he t a).mp ha).2.2) n
  exact False.elim ((not_lt_of_ge (hu.trans (cap n))) hover)

end
end UniquePairs

theorem OMA.solution : OMA.R_infinitely_many_unique_sums_in_an_infinite_b2_two_set_R1.H2 :=
  UniquePairs.two_labels
