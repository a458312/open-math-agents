import OMAReductions.R_infinitely_many_unique_sums_in_an_infinite_b2_two_set_R1

-- Credit: @a458312
-- Source: https://github.com/alchemist2014/left-to-solve-research/releases/tag/unique-products-and-sums-v3

/-! The short ray argument in Jamar Johnson’s work on unique sums. -/
namespace UniqueRay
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

lemma scale_le (A : Set ℕ) {e : ℕ} (he : 0 < e) (j : ℕ) :
    r {i : ℕ | i * e ∈ A} j ≤ r A (j*e) := by
  rw [lower_count, lower_count]
  apply Finset.card_le_card_of_injOn (fun a => a * e)
  · intro a ha
    obtain ⟨hl,ha,hb⟩ := mem_filter.mp ha
    obtain ⟨_,hh⟩ := mem_Icc.mp hl
    have hu := Nat.mul_le_mul_right e (show a + a ≤ j by omega)
    rw [add_mul] at hu
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,show a*e ≤ j*e / 2 by omega⟩,ha,by rw [← Nat.sub_mul]; exact hb⟩
  · intro a _ b _ hab
    exact Nat.mul_right_cancel he hab

lemma split_gen {A : Set ℕ} (h0 : 0 ∈ A) (e : ℕ) {n : ℕ} (hn : n ∈ A) :
    ∃ i : ℕ, ∃ b ∈ AddSubmonoid.closure {q : ℕ | 0 < q ∧ r A q = 1 ∧ q ≠ e}, n = i*e+b := by
  have hh := generate h0 hn
  clear hn
  induction hh using AddSubmonoid.closure_induction with
  | mem x hx =>
    by_cases h : x = e
    · exact ⟨1,0,zero_mem _, by simp [h]⟩
    · exact ⟨0,x,AddSubmonoid.subset_closure ⟨hx.1,hx.2,h⟩,by simp⟩
  | zero => exact ⟨0,0,zero_mem _,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨i,u,hu,rfl⟩ := hx
    obtain ⟨j,v,hv,rfl⟩ := hy
    exact ⟨i+j,u+v,add_mem hu hv,by ring⟩

/-- The ray obstruction. If no short multiple can be made from other
singleton sums, all representations on the initial ray lie on that ray. -/
theorem ray {A : Set ℕ} (h0 : 0 ∈ A) (cap : ∀ n : ℕ, r A n ≤ 2)
    (e : ℕ) (he : 0 < e) (hr : r A e = 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 9 ∧
      k * e ∈ AddSubmonoid.closure {q : ℕ | 0 < q ∧ r A q = 1 ∧ q ≠ e} := by
  by_contra h
  let B : Set ℕ := {i : ℕ | i*e ∈ A}
  have hb : 0 ∈ B := by simpa [B] using h0
  have hc : ∀ n, r B n ≤ 2 := fun n => (scale_le A he n).trans (cap _)
  have heq : ∀ j, 0 < j → j ≤ 9 → (j ∈ ({1} : Finset ℕ) ↔ r B j = 1) := by
    intro j hj hj9
    have hh : r B j = r A (j*e) := by
      apply scale_eq A he
      intro a ha b hb' hab
      obtain ⟨i,u,hu,hai⟩ := split_gen h0 e ha
      obtain ⟨l,v,hv,hbl⟩ := split_gen h0 e hb'
      have heq : j*e = (i+l)*e + (u+v) := by rw [← hab, hai, hbl]; ring
      have hle : i+l ≤ j := Nat.le_of_mul_le_mul_right (by omega) he
      by_cases hjl : i+l = j
      · rw [hjl] at heq
        have hu0 : u=0 := by omega
        exact ⟨i,by rw [hai,hu0,add_zero,mul_comm]⟩
      · exfalso
        refine h ⟨j-(i+l),by omega,by omega,?_⟩
        rw [Nat.sub_mul, show j*e - (i+l)*e = u+v by omega]
        exact add_mem hu hv
    rw [mem_singleton,hh]
    constructor
    · rintro rfl
      simpa using hr
    · intro h1
      by_contra hj1
      have hne : j*e ≠ e := fun hje => hj1 (Nat.mul_right_cancel he (hje.trans (one_mul e).symm))
      exact h ⟨j,hj,hj9,AddSubmonoid.subset_closure ⟨Nat.mul_pos hj he,h1,hne⟩⟩
  have hm := reconstruct hb hc {1} 9 heq
  have hf := run_lower hb (s := run {1} 9) (fun a ha => ((hm a).mp ha).2.2) 10
  have hc10 := hc 10
  have hg : 2 < cnt (run {1} 9) 10 := by decide +kernel
  unfold cnt at hg
  omega

end
end UniqueRay

theorem OMA.solution : OMA.R_infinitely_many_unique_sums_in_an_infinite_b2_two_set_R1.H1 :=
  fun _ h0 cap => UniqueRay.ray h0 cap
