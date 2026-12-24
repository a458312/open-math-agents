import OMAReductions.R_oeis_a237671_R1_H2_R1

-- Step oeis-a237671.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a237671.R1.H2.R1
-- Credit: @a458312

namespace BlockProof
open OMA.S_oeis_a237671 OMA.R_oeis_a237671_R1_H2_R1
variable {B x y z k i j K : ℕ}

lemma nz_length (l : List ℕ) (u v : ℕ)
    (ne : ∀ j, u ≤ j → j < u + v → (l[j]?).getD 0 ≠ 0) :
    v ≤ (l.filter (· != 0)).length := by
  induction l generalizing u v with
  | nil =>
    by_contra! h
    exact ne u le_rfl (by simpa using h) rfl
  | cons a t ih =>
    cases u with
    | succ u =>
      have h := ih u v (fun j hj hj' => ne (j+1) (by omega) (by omega))
      rw [List.filter_cons]
      split
      · exact Nat.le_succ_of_le h
      exact h
    | zero =>
      cases v with
      | zero => exact Nat.zero_le _
      | succ v =>
        have ha : a ≠ 0 := ne 0 le_rfl (by omega)
        have h := ih 0 v (fun j hj hj' => ne (j+1) (by omega) (by omega))
        simpa [List.filter_cons,ha] using Nat.succ_le_succ h

lemma find_blank (hb : 2 ≤ B) (hs : ((Nat.digits B x).filter (· != 0)).length ≤ K)
    (u : ℕ) : ∃ j, u ≤ j ∧ j ≤ u+K ∧ x / B^j % B = 0 := by
  by_contra! n
  have h := nz_length (Nat.digits B x) u (K+1) (fun j hj hj' => by
    rw [← column_get hb]
    exact n j hj (by omega))
  omega

lemma zero_rem (hv : 0 < x) (hi : x < 2*B) (he : x % B = 0) : x = B := by
  by_cases h : x < B
  · rw [Nat.mod_eq_of_lt h] at he
    omega
  rw [Nat.mod_eq_sub_mod (by omega : B ≤ x),Nat.mod_eq_of_lt (by omega : x-B < B)] at he
  omega

/-- Only the units position can have raw sum B and digit zero.
Every later internal zero has raw sum exactly B-1. -/
theorem zero_pair (hb : 2 ≤ B)
    (hx : (Nat.digits B x).Pairwise (fun a b => b ≤ a))
    (hy : (Nat.digits B y).Pairwise (fun a b => b ≤ a))
    (hj : 0 < j) (inside : j < (Nat.digits B x).length ∨ j < (Nat.digits B y).length)
    (hz : (x+y)/B^j % B = 0) :
    x/B^j % B + y/B^j % B + 1 = B := by
  have pos : 0 < x/B^j % B + y/B^j % B := by
    rcases inside with h|h
    · exact Nat.add_pos_left (inside_pos hb hx h) _
    exact Nat.add_pos_right _ (inside_pos hb hy h)
  have xl := Nat.mod_lt (x/B^j) (show 0 < B by omega)
  have yl := Nat.mod_lt (y/B^j) (show 0 < B by omega)
  have ult : x/B^j % B + y/B^j % B < B := by
    by_contra! h
    obtain _|i := j
    · omega
    have ax : x/B^(i+1) % B ≤ x/B^i % B := columns_mono hb hx (Nat.le_succ i)
    have ay : y/B^(i+1) % B ≤ y/B^i % B := columns_mono hb hy (Nat.le_succ i)
    have hc := next_carry hb (h.trans (Nat.add_le_add ax ay))
    rw [carry_step hb hc,sum_rem] at hz
    have he := zero_rem (by omega) (by omega) hz
    omega
  rw [Nat.add_div (by positivity : 0 < B^j),sum_rem] at hz
  split_ifs at hz
  · exact zero_rem (by omega) (by omega) hz
  have he := zero_rem (by omega) (by omega) hz
  omega

/-- If the sum leaves at most K nonzero digits, its parents have a
complementary constant block except for the first K+1 and last K columns. -/
theorem core_column (hb : 2 ≤ B)
    (hx : (Nat.digits B x).Pairwise (fun a b => b ≤ a))
    (hy : (Nat.digits B y).Pairwise (fun a b => b ≤ a))
    (few : ((Nat.digits B (x+y)).filter (· != 0)).length ≤ K)
    (lo : K < j) (hi : j+K < max (Nat.digits B x).length (Nat.digits B y).length) :
    x/B^j % B + y/B^j % B + 1 = B := by
  obtain ⟨a,ha,ha',ea⟩ := find_blank hb few 1
  obtain ⟨c,hc,hc',ec⟩ := find_blank hb few j
  have hac : a ≤ j := by omega
  have ua := zero_pair hb hx hy ha (by omega) ea
  have uc := zero_pair hb hx hy (by omega) (by omega) ec
  have wa : x/B^j % B + y/B^j % B ≤ x/B^a % B + y/B^a % B :=
    Nat.add_le_add (columns_mono hb hx hac) (columns_mono hb hy hac)
  have wc : x/B^c % B + y/B^c % B ≤ x/B^j % B + y/B^j % B :=
    Nat.add_le_add (columns_mono hb hx hc) (columns_mono hb hy hc)
  omega

lemma plus_term (B k : ℕ) :
    b B (k+2) = sortDigits B (b B k + b B (k+1)) := by rw [Nat.add_comm (b B k)]; rfl

lemma sum_length (hb : 2 ≤ B) (k : ℕ) :
    (Nat.digits B (b B (k+2))).length =
      ((Nat.digits B (b B k + b B (k+1))).filter (· != 0)).length := by
  rw [plus_term B k]
  exact (info hb _).2.length_eq

lemma growth (hb : 2 ≤ B) (k : ℕ) :
    (Nat.digits B (b B (k+2))).length ≤
      max (Nat.digits B (b B k)).length (Nat.digits B (b B (k+1))).length + 1 := by
  rw [sum_length hb]
  refine (List.length_filter_le _ _).trans ?_
  let L := max (Nat.digits B (b B k)).length (Nat.digits B (b B (k+1))).length
  have l : b B k < B^L :=
    (Nat.lt_base_pow_length_digits hb).trans_le (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  have r : b B (k+1) < B^L :=
    (Nat.lt_base_pow_length_digits hb).trans_le (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  have e : b B k + b B (k+1) < B^(L+1) := by
    rw [pow_succ]
    have := Nat.mul_le_mul_left (B^L) hb
    omega
  have he := Nat.length_digitsAppend hb (L+1) e
  rw [Nat.digitsAppend, List.length_append] at he
  exact le_of_le_of_eq (Nat.le_add_right _ _) he

/-- A severe contraction determines a common block, including its values
at a fixed position independent of the two input lengths. -/
theorem complementary (hb : 2 ≤ B)
    (hx : (Nat.digits B x).Pairwise (fun a b => b ≤ a))
    (hy : (Nat.digits B y).Pairwise (fun a b => b ≤ a))
    (few : ((Nat.digits B (x+y)).filter (· != 0)).length ≤ K)
    (longx : K+1 < (Nat.digits B x).length)
    (longy : K+1 < (Nat.digits B y).length)
    (tall : 2*K+1 < max (Nat.digits B x).length (Nat.digits B y).length) :
    let a := x/B^(K+1) % B
    let c := y/B^(K+1) % B
    0 < a ∧ 0 < c ∧ a+c+1 = B ∧
    (Nat.digits B x).length ≤ (Nat.digits B y).length + K ∧
    (Nat.digits B y).length ≤ (Nat.digits B x).length + K ∧
    ∀ j, K < j → j+K < max (Nat.digits B x).length (Nat.digits B y).length →
      x/B^j % B = a ∧ y/B^j % B = c := by
  let H := max (Nat.digits B x).length (Nat.digits B y).length
  have ha := inside_pos hb hx longx
  have hc := inside_pos hb hy longy
  have e := core_column (j:=K+1) hb hx hy few (Nat.lt_succ_self K) (by omega)
  have both : ∀ j, K < j → j+K < H →
      x/B^j % B = x/B^(K+1) % B ∧ y/B^j % B = y/B^(K+1) % B := by
    intro j lj hj
    have q := core_column hb hx hy few lj hj
    have ax : x/B^j % B ≤ x/B^(K+1) % B := columns_mono hb hx lj
    have ay : y/B^j % B ≤ y/B^(K+1) % B := columns_mono hb hy lj
    omega
  refine ⟨ha,hc,e,?_,?_,both⟩
  · by_contra! h
    have one := (both _ (Nat.lt_trans (Nat.lt_succ_self K) longy)
      (by unfold H;omega)).2
    have two := outside_zero (x:=y) hb le_rfl
    omega
  by_contra! h
  have one := (both _ (Nat.lt_trans (Nat.lt_succ_self K) longx)
    (by unfold H;omega)).1
  have two := outside_zero (x:=x) hb le_rfl
  omega

lemma forward (hb : 2 ≤ B) (i : ℕ) :
    (Nat.digits B (b B (i+5))).length ≤
      max (Nat.digits B (b B (i+2))).length (Nat.digits B (b B (i+3))).length + 2 := by
  have hu := growth hb (i+2)
  have hv := growth hb (i+3)
  simp only [Nat.add_assoc, Nat.reduceAdd] at hu hv
  omega

theorem isolated (hb : 2 ≤ B) (i K : ℕ)
    (short : (Nat.digits B (b B (i+3))).length ≤ K)
    (left : 2*K+3 < (Nat.digits B (b B (i+1))).length)
    (right : 2*K+3 < (Nat.digits B (b B (i+5))).length) :
    let x := b B (i+1)
    let y := b B (i+2)
    ∃ a c : ℕ, 0 < a ∧ 0 < c ∧ a+c+1 = B ∧
      (Nat.digits B x).length ≤ (Nat.digits B y).length + K ∧
      (Nat.digits B y).length ≤ (Nat.digits B x).length + K ∧
      ∀ j, K < j → j+K < max (Nat.digits B x).length (Nat.digits B y).length →
        x/B^j % B = a ∧ y/B^j % B = c := by
  have hf := forward hb i
  have ly : K+1 < (Nat.digits B (b B (i+2))).length := by omega
  have few := (sum_length hb (i+1)).symm.le.trans short
  exact ⟨_,_,complementary hb (sorted_term hb (i+1)) (sorted_term hb (i+2))
    few (by omega) ly (by omega)⟩

lemma past_small (hb : 2 ≤ B) {c : ℕ}
    (hx : x/B^i % B = c) (hy : (Nat.digits B y).length ≤ i)
    (hc : c+1 < B) :
    (x+y)/B^(i+1) = x/B^(i+1) + y/B^(i+1) := by
  have he := Nat.add_div (a:=x) (b:=y) (show 0 < B^i by positivity)
  have h := move_carry hb he
  rw [outside_zero hb hy,hx] at h
  have lt : c+0+(if B^i ≤ x%B^i + y%B^i then 1 else 0) < B := by split <;> omega
  rw [Nat.div_eq_of_lt lt,Nat.add_zero] at h
  exact h

lemma unmoved (hb : 2 ≤ B) {c : ℕ}
    (block : x/B^i % B = c) (hnext : x/B^(i+1)%B = c)
    (hy : (Nat.digits B y).length ≤ i) (hc : c+1 < B) :
    (x+y)/B^(i+1) % B = c := by
  rw [past_small hb block hy hc, Nat.add_mod, outside_zero (x:=y) hb (by omega), hnext]
  simp [Nat.mod_eq_of_lt (by omega : c < B)]

lemma peak_lift (hb : 2 ≤ B) {c : ℕ}
    (hs : (Nat.digits B x).Pairwise (fun a b => b ≤ a))
    (start : 0 < y%B) (block : x/B^(K+1) % B = c) (small : (Nat.digits B y).length ≤ K)
    (room : c+1 < B) :
    c < sortDigits B (x+y) % B := by
  by_contra! h
  have cap (j : ℕ) := (peak_dom hb (x+y) j).trans h
  have mono (j : ℕ) (hj : j ≤ K+1) : c ≤ x/B^j % B :=
    block ▸ columns_mono hb hs hj
  have base : B ≤ x%B + y%B := by
    by_contra! h0
    have low := mono 0 (Nat.zero_le _)
    have high := cap 0
    simp only [pow_zero,Nat.div_one] at low high
    rw [Nat.add_mod, Nat.mod_eq_of_lt h0] at high
    omega
  have chain : ∀ i, i ≤ K →
      (x+y)/B^(i+1) = x/B^(i+1) + y/B^(i+1) + 1 := by
    intro i
    induction i with
    | zero =>
      intro _
      exact carry_step hb (next_carry hb (by simpa using base))
    | succ i ih =>
      intro le
      have prev := ih (by omega)
      apply carry_adv hb prev
      by_contra! smallsum
      have high := cap (i+1)
      rw [prev,sum_rem,Nat.mod_eq_of_lt smallsum] at high
      have lower := mono (i+1) (by omega)
      omega
  have high := cap (K+1)
  rw [chain K le_rfl,sum_rem,block,outside_zero (x:=y) hb (by omega),Nat.add_zero,
    Nat.mod_eq_of_lt room] at high
  omega

lemma seed_pos (hb : 2 ≤ B) (k : ℕ) : 0 < b B (k+1) % B := by
  have nonzero : b B (k+1) ≠ 0 := by
    induction k with
    | zero => simp [b]
    | succ k ih =>
      have t : b B k + b B (k+1) ≠ 0 := by omega
      have hm := List.getLast_mem (Nat.digits_ne_nil_iff_ne_zero (b := B) |>.mpr t)
      have good := (List.mem_filter (p:=fun x : ℕ => x != 0)).mpr
        ⟨hm,bne_iff_ne.mpr (Nat.getLast_digit_ne_zero B t)⟩
      have found := (info hb _).2.mem_iff.mpr good
      intro e
      rw [← plus_term B k,e] at found
      simp at found
  have hp := List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero (b := B) |>.mpr nonzero)
  simpa using inside_pos hb (sorted_term hb (k+1)) hp

/-- Adding a short word changes only a controlled number of columns
of a nonmaximal long plateau, even after sorting the sum. -/
theorem kept {H c : ℕ} (hb : 2 ≤ B) (hc : 0 < c) (room : c+1 < B)
    (wide : 2*K+2 < H) (upper : (Nat.digits B y).length ≤ H)
    (short : (Nat.digits B z).length ≤ K)
    (block : ∀ i, K < i → i+K < H → y/B^i % B = c) :
    (Nat.digits B (sortDigits B (y+z))).length ≤ H+1 ∧
    ∀ j, 2*K+3 ≤ j → j+2*K+2 < H → sortDigits B (y+z)/B^j % B = c := by
  have hs := (info hb (y+z)).2.length_eq.le.trans
    ((List.length_filter_le _ _).trans (total_width hb upper (short.trans (by omega))))
  refine ⟨hs,?_⟩
  let n := H-(2*K+2)
  have count : n ≤ (Nat.digits B (sortDigits B (y+z))).count c := by
    apply many_at (i:=K+2) hb hc (by unfold n;omega)
    intro j lj hj
    unfold n at hj
    obtain _|j := j
    · omega
    exact unmoved hb (block j (by omega) (by omega))
      (block (j+1) (by omega) (by omega)) (short.trans (by omega)) room
  intro j lo hi
  exact restore_at hb (info hb _).1 count (by unfold n;omega) (by unfold n;omega)

/-- A sorted positive word has middle value d with error E at height H.
For d=0 the word is short. For d>0 it has a strict spike at its units. -/
def Plateau (B H E d x : ℕ) : Prop :=
  (Nat.digits B x).length ≤ H+E ∧ d < x%B ∧
  ∀ j, E ≤ j → j+E < H → x/B^j % B = d

variable {E H a c : ℕ}

lemma Plateau.short (hb : 2 ≤ B) (h : (Nat.digits B x).length ≤ E)
    (pos : 0 < x%B) : Plateau B H E 0 x :=
  ⟨h.trans (by omega),pos,fun _ l _ => outside_zero hb (h.trans l)⟩

lemma dip_seed (hb : 2 ≤ B) (i K : ℕ)
    (short : (Nat.digits B (b B (i+3))).length ≤ K)
    (left : 4*K+7 < (Nat.digits B (b B (i+1))).length)
    (right : 4*K+7 < (Nat.digits B (b B (i+5))).length) :
    let H := max (Nat.digits B (b B (i+1))).length (Nat.digits B (b B (i+2))).length
    ∃ c, 0 < c ∧ c < B-1 ∧ Plateau B H (2*K+3) 0 (b B (i+3)) ∧
      Plateau B H (2*K+3) c (b B (i+4)) := by
  let H := max (Nat.digits B (b B (i+1))).length (Nat.digits B (b B (i+2))).length
  obtain ⟨a,c,ha,hc,eq,_,_,rows⟩ := isolated hb i K short (by omega) (by omega)
  have room : c+1 < B := by omega
  have wide : 2*K+2 < H := by unfold H;omega
  have block : ∀ j, K < j → j+K < H → b B (i+2)/B^j % B = c :=
    fun j lj hj => (rows j lj hj).2
  have u := kept hb hc room wide (le_max_right _ _) short block
  have top := peak_lift hb (sorted_term hb (i+2)) (seed_pos hb (i+2))
    (block (K+1) (by omega) (by omega)) short room
  rw [← plus_term B (i+2)] at u top
  exact ⟨c,hc,by omega,Plateau.short hb (short.trans (by omega)) (seed_pos hb (i+2)),
    u.1.trans (by omega),top, fun j lj hj => u.2 j lj (by omega)⟩

end BlockProof

theorem OMA.solution : OMA.R_oeis_a237671_R1_H2_R1.H1 := by
  intro B hB i K short left right
  obtain ⟨c,hc,small,zero,one⟩ :=
    BlockProof.dip_seed (B:=B) (by omega) i K short left right
  exact ⟨_,c,le_max_left _ _,hc,small,zero,one⟩
