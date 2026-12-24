import OMAReductions.R_oeis_a237671_R1_H2_R1

-- Step oeis-a237671.R1.H2.R1.H2: hypothesis H2 of reduction oeis-a237671.R1.H2.R1
-- Credit: @a458312

namespace BlockProof
open OMA.S_oeis_a237671 OMA.R_oeis_a237671_R1_H2_R1
variable {B x y z k i j K : ℕ}

lemma zero_burst (hb : 2 ≤ B)
    (hx : (Nat.digits B x).Pairwise (fun a b => b ≤ a))
    (hy : (Nat.digits B y).Pairwise (fun a b => b ≤ a))
    (first : B ≤ x%B + y%B)
    (lo : 0 < j) (eq : x/B^j % B + y/B^j % B + 1 = B) :
    (x+y)/B^j % B = 0 := by
  have hc : ∀ i, 0 < i → i ≤ j → (x+y)/B^i = x/B^i + y/B^i + 1 := by
    intro i
    induction i with
    | zero => omega
    | succ i ih =>
      intro _ le
      by_cases h : i = 0
      · subst i
        exact carry_step hb (next_carry hb (by simpa using first))
      have ax : x/B^j%B ≤ x/B^i%B := columns_mono hb hx (by omega)
      have ay : y/B^j%B ≤ y/B^i%B := columns_mono hb hy (by omega)
      exact carry_adv hb (ih (by omega) (by omega)) (by omega)
  rw [hc _ lo le_rfl,sum_rem,eq,Nat.mod_self]

lemma zero_strip (l : List ℕ) (u v H : ℕ)
    (bound : l.length ≤ H) (hu : u+v ≤ H)
    (block : ∀ j, u ≤ j → j < u+v → (l[j]?).getD 0 = 0) :
    (l.filter (· != 0)).length + v ≤ H := by
  by_cases cut : u ≤ l.length
  · have h := segment_filter (· == 0) l u (min v (l.length-u)) (by omega) (by
      intro j hj hj'
      exact beq_iff_eq.mpr (block j hj (by omega)))
    rw [← List.count_eq_length_filter] at h
    have := split_count l 0
    omega
  have := List.length_filter_le (fun a : ℕ => a != 0) l
  omega

/-- Before the central columns, the carry can stop at an exceptional
column. It still leaves a digit strictly above the central value. -/
lemma rising (hb : 2 ≤ B) {d j : ℕ}
    (hx : (Nat.digits B x).Pairwise (fun a b => b ≤ a))
    (hy : (Nat.digits B y).Pairwise (fun a b => b ≤ a))
    (start : d < x%B + y%B) (block : x/B^j % B + y/B^j % B = d)
    (room : d+1 < B) : d < sortDigits B (x+y) % B := by
  by_contra! h
  have cap (i : ℕ) := (peak_dom hb (x+y) i).trans h
  have mono (i : ℕ) (hi : i ≤ j) : d ≤ x/B^i % B + y/B^i % B :=
    block ▸ Nat.add_le_add (columns_mono hb hx hi) (columns_mono hb hy hi)
  have base : B ≤ x%B + y%B := by
    by_contra! h0
    have high := cap 0
    simp only [pow_zero,Nat.div_one] at high
    rw [Nat.add_mod, Nat.mod_eq_of_lt h0] at high
    omega
  have chain : ∀ i, i ≤ j →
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
      have lower := mono (i+1) le
      omega
  have stop := move_carry hb (Nat.add_div (a:=x) (b:=y) (show 0 < B^j by positivity))
  rw [block] at stop
  have lt : d+(if B^j ≤ x%B^j + y%B^j then 1 else 0) < B := by split <;> omega
  rw [Nat.div_eq_of_lt lt,Nat.add_zero] at stop
  have adv := chain j le_rfl
  omega

lemma above (hb : 2 ≤ B) {a c : ℕ}
    (hx : (Nat.digits B x).Pairwise (fun a b => b ≤ a))
    (hy : (Nat.digits B y).Pairwise (fun a b => b ≤ a))
    (ax : a < x%B) (cy : c < y%B)
    (bx : x/B^i % B = a) (by' : y/B^i % B = c) :
    (a+c) % (B-1) < sortDigits B (x+y) % B := by
  have p := Nat.mod_lt x (show 0 < B by omega)
  have q := Nat.mod_lt y (show 0 < B by omega)
  by_cases small : a+c < B-1
  · rw [Nat.mod_eq_of_lt small]
    exact rising (j:=i) hb hx hy (by omega) (by rw [bx,by']) (by omega)
  have high := peak_dom hb (x+y) 0
  rw [pow_zero,Nat.div_one,Nat.add_mod,
    Nat.mod_eq_sub_mod (by omega : B ≤ x%B + y%B),Nat.mod_eq_of_lt (by omega :
      x%B+y%B-B < B)] at high
  rw [Nat.mod_eq_sub_mod (by omega : B-1 ≤ a+c),
    Nat.mod_eq_of_lt (by omega : a+c-(B-1)<B-1)]
  omega

lemma middle_add (hb : 2 ≤ B) {d : ℕ}
    (hx : (Nat.digits B x).Pairwise (fun a b => b ≤ a))
    (hy : (Nat.digits B y).Pairwise (fun a b => b ≤ a))
    (first : d < x%B + y%B)
    (cur : x/B^i % B + y/B^i % B = d)
    (nxt : x/B^(i+1) % B + y/B^(i+1) % B = d) :
    (x+y)/B^(i+1) % B = d % (B-1) := by
  have p := Nat.mod_lt x (show 0 < B by omega)
  have q := Nat.mod_lt y (show 0 < B by omega)
  by_cases small : d < B-1
  · have step := move_carry hb (Nat.add_div (a:=x) (b:=y) (show 0 < B^i by positivity))
    rw [cur] at step
    have lt : d+(if B^i ≤ x%B^i + y%B^i then 1 else 0) < B := by split <;> omega
    rw [Nat.div_eq_of_lt lt] at step
    simp only [Nat.add_zero] at step
    rw [step,Nat.add_mod,nxt,Nat.mod_eq_of_lt (by omega : d < B),Nat.mod_eq_of_lt small]
  rw [Nat.mod_eq_sub_mod (by omega : B-1 ≤ d),
    Nat.mod_eq_of_lt (by omega : d-(B-1) < B-1)]
  by_cases e : d = B-1
  · rw [zero_burst hb hx hy (by omega) (by omega) (by omega),e,Nat.sub_self]
  have step := carry_step hb (next_carry (x:=x) (y:=y) (j:=i) hb (by omega))
  rw [step,sum_rem,nxt,Nat.mod_eq_sub_mod (by omega : B ≤ d+1),
    Nat.mod_eq_of_lt (by omega : d+1-B < B)]
  omega

/-- A sorted positive word has middle value d with error E at height H.
For d=0 the word is short. For d>0 it has a strict spike at its units. -/
def Plateau (B H E d x : ℕ) : Prop :=
  (Nat.digits B x).length ≤ H+E ∧ d < x%B ∧
  ∀ j, E ≤ j → j+E < H → x/B^j % B = d

variable {E H a c : ℕ}

theorem Plateau.next (hb : 2 ≤ B)
    (hx : (Nat.digits B x).Pairwise (fun a b => b ≤ a))
    (hy : (Nat.digits B y).Pairwise (fun a b => b ≤ a))
    (wide : 2*E+1 < H)
    (px : Plateau B H E a x) (py : Plateau B H E c y) :
    Plateau B H (3*E+2) ((a+c)%(B-1)) (sortDigits B (x+y)) := by
  let d := (a+c)%(B-1)
  let n := H-(2*E+1)
  have nx := px.2.2
  have ny := py.2.2
  have wt := total_width hb px.1 py.1
  have top := above hb hx hy px.2.1 py.2.1 (nx E le_rfl (by omega)) (ny E le_rfl (by omega))
  have start : a+c < x%B + y%B := Nat.add_lt_add px.2.1 py.2.1
  have strip : ∀ j, E+1 ≤ j → j < E+1+n → (x+y)/B^j % B = d := by
    intro j lj hj
    unfold n at hj
    obtain _|j := j
    · omega
    exact middle_add hb hx hy start
      (by rw [nx j (by omega) (by omega),ny j (by omega) (by omega)])
      (by rw [nx (j+1) (by omega) (by omega),ny (j+1) (by omega) (by omega)])
  have reduced := (info hb (x+y)).2.length_eq.le.trans ((List.length_filter_le _ _).trans wt)
  refine ⟨reduced.trans (by omega),top,?_⟩
  intro j lo hi
  change sortDigits B (x+y)/B^j % B = d
  by_cases zero : d = 0
  · have lost := zero_strip (Nat.digits B (x+y)) (E+1) n (H+E+1) wt
      (by unfold n;omega) (fun j lj hj => by rw [← column_get hb,strip j lj hj,zero])
    rw [zero]
    apply outside_zero hb
    rw [(info hb _).2.length_eq]
    unfold n at lost
    omega
  have many := many_at hb (Nat.pos_of_ne_zero zero) (by unfold n;omega : 0 < n) strip
  exact restore_at hb (info hb _).1 many (by unfold n;omega) (by unfold n;omega)

end BlockProof

theorem OMA.solution : OMA.R_oeis_a237671_R1_H2_R1.H2 := by
  intro B hb H E a c x y hx hy wide px py
  exact BlockProof.Plateau.next (B:=B) (x:=x) (y:=y) (H:=H) (E:=E) (a:=a) (c:=c)
    hb hx hy wide px py
