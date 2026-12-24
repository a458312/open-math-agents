import OMAReductions.R_oeis_a261725_R2_H2_R1_H3_R1

-- Credit: @a458312

namespace Decimal
open OMA.S_oeis_a261725 Finset
noncomputable section
open scoped Classical

/-!
Prove the two-layer transfer for first-return recovery.
Only the old starting cell may be marked in the upper half.
The first new offset there forces the immediate downward move.
The second part of the repair is then replayed in the lower half.
No assumptions on the number, positions or shape of the other holes.
-/

lemma same_digit {j k : ℕ} (hj : j < k) (x : ℕ) :
    (10^k+x) / 10^j % 10 = x / 10^j % 10 := by
  obtain ⟨r, hr⟩ := pow_dvd_pow (10:ℕ) (show j+1 ≤ k by omega)
  rw [hr,pow_succ,mul_assoc,add_comm, Nat.add_mul_div_left _ _ (by positivity),
    Nat.add_mul_mod_self_left]

lemma translate {k x y : ℕ} (hx : x < 10^k) (hy : y < 10^k) :
    Adj (10^k+x) (10^k+y) ↔ Adj x y := by
  constructor
  · rintro ⟨j,h⟩
    have hj : j < k := by
      by_contra! hle
      have := Nat.pow_le_pow_right (by decide : 0 < 10) hle
      rcases h with h|h <;> omega
    rw [same_digit hj,same_digit hj] at h
    exact ⟨j,by omega⟩
  rintro ⟨j,h⟩
  have hj : j < k := by
    by_contra! hle
    have := Nat.pow_le_pow_right (by decide : 0 < 10) hle
    rcases h with h|h <;> omega
  refine ⟨j,?_⟩
  rw [same_digit hj,same_digit hj]
  omega

lemma digit_bound {k j x : ℕ} (hx : x < 10^k) (hj : j < k) :
    x + 10^j < 10^k ∨ x / 10^j % 10 = 9 := by
  obtain ⟨r,hr⟩ := pow_dvd_pow (10:ℕ) (show j+1 ≤ k by omega)
  rw [hr,pow_succ,mul_assoc] at hx ⊢
  have hb : 0 < (10:ℕ)^j := by positivity
  have hdiv := (Nat.div_lt_iff_lt_mul hb).mpr (show x < (10*r)*10^j by rwa [mul_comm])
  by_cases h : x/10^j+1 < 10*r
  · left
    rw [mul_comm,← Nat.div_lt_iff_lt_mul hb, Nat.add_div_right _ hb]
    exact h
  right
  omega

lemma cross_up {k x y : ℕ} (hx : x < 10^k) (hy : 10^k ≤ y) (ha : Adj x y) :
    ∃ j ≥ k, y = x + 10^j := by
  rcases ha with ⟨j,⟨he,hc⟩|⟨he,_⟩⟩
  · refine ⟨j,?_,he⟩
    by_contra! hj
    have := digit_bound hx hj
    omega
  exact (not_le_of_gt (hx.trans_le hy) (he.symm ▸ Nat.le_add_right y (10^j) : y ≤ x)).elim

lemma only_down {k x y : ℕ} (hx : x < 10^k) (hy : y < 10^k)
    (ha : Adj (10^k+x) y) : y = x := by
  have h : Adj y (10^k+x) := by
    obtain ⟨j,h⟩ := ha
    exact ⟨j,h.symm⟩
  obtain ⟨j,hj,e⟩ := cross_up hy (by omega : 10^k ≤ 10^k+x) h
  rcases hj.eq_or_lt with he|hl
  · subst j; omega
  have hp := Nat.pow_le_pow_right (by decide : 0 < 10) (show k+1 ≤ j by omega)
  rw [pow_succ] at hp
  omega

lemma zero_digit {k x : ℕ} (hx : x < 10^k) : Adj x (10^k+x) :=
  ⟨k,Or.inl ⟨add_comm .., by rw [Nat.div_eq_of_lt hx]; decide⟩⟩

/-- A finite greedy scan. The starting vertex is unrestricted. A scan
ends at a vertex with no unused neighbor in this box. -/
structure Scan (B : ℕ) (u : ℕ → ℕ) (L : ℕ) : Prop where
  inside : ∀ i ≤ L, u i < B
  unique : ∀ i ≤ L, ∀ j ≤ L, u i = u j → i = j
  edge : ∀ i < L, Adj (u i) (u (i+1))
  rule : ∀ i ≤ L, ∀ y < B, Adj (u i) y → (∀ j ≤ i, u j ≠ y) →
    i < L ∧ u (i+1) ≤ y

/-- A common vertex of all possible scans of this box. -/
def Common (B y : ℕ) := ∀ u L, Scan B u L → ∃ j ≤ L, u j = y

/-- Parent relation: x is the least neighbor of y and is lower than y. -/
def Child (x y : ℕ) : Prop :=
  x < y ∧ Adj y x ∧ ∀ z, Adj y z → x ≤ z

def Hit (f : ℕ → ℕ) (L m : ℕ) : Prop := ∃ i ≤ L, f i = m

/-- A finite prefix. It need not get stuck at its last step. -/
structure Trail (B : ℕ) (f : ℕ → ℕ) (L : ℕ) : Prop where
  inside : ∀ i ≤ L, f i < B
  unique : ∀ i ≤ L, ∀ j ≤ L, f i = f j → i = j
  edge : ∀ i < L, Adj (f i) (f (i+1))
  rule : ∀ i < L, ∀ y, Adj (f i) y → (∀ j ≤ i, f j ≠ y) → f (i+1) ≤ y

section
variable {B C L M : ℕ} {f g : ℕ → ℕ}

/-- A fresh parent must be taken immediately. -/
lemma Scan.down (hf : Scan B f L) {x i : ℕ} (hi : i ≤ L)
    (hc : Child x (f i)) (hp : ∀ j ≤ i, f j ≠ x) :
    i < L ∧ f (i+1) = x := by
  obtain ⟨hl,hu⟩ := hf.rule i hi x (hc.1.trans (hf.inside i hi)) hc.2.1 hp
  exact ⟨hl,le_antisymm hu (hc.2.2 _ (hf.edge i hl))⟩

lemma Scan.trail (hf : Scan B f L) {b : ℕ} (hb : b ≤ L) : Trail B f b := by
  refine ⟨fun i hi => hf.inside i (hi.trans hb),
    fun i hi j hj => hf.unique i (hi.trans hb) j (hj.trans hb),
    fun i hi => hf.edge i (hi.trans_le hb),?_⟩
  intro i hi y ha hp
  by_cases hy : y < B
  · exact (hf.rule i (by omega) y hy ha hp).2
  exact le_trans (hf.inside (i+1) (by omega)).le (by omega)

/-- Reusing a prefix is sound even in a larger box, provided the old
prefix is disjoint from the initial marks in the new scan. -/
theorem Trail.replay (hf : Trail B f L) (hg : Scan C g M) (hBC : B ≤ C)
    {r b : ℕ} (hr : r ≤ M) (hb : b ≤ L) (hx : g r = f 0)
    (hd : ∀ j < r, ∀ i ≤ b, g j ≠ f i) :
    ∀ i ≤ b, r+i ≤ M ∧ g (r+i) = f i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    cases i with
    | zero => exact ⟨hr,hx⟩
    | succ i =>
      have hil : i < L := hi.trans hb
      obtain ⟨hm,eq⟩ := ih i (by omega) (by omega)
      have fresh : ∀ j ≤ r+i, g j ≠ f (i+1) := by
        intro j hj
        by_cases lt : j < r
        · exact hd j lt (i+1) hi
        have hji : j-r ≤ i := by omega
        have e := (ih (j-r) (by omega) (by omega)).2
        rw [show r+(j-r) = j by omega] at e
        intro hy
        have := hf.unique (j-r) (by omega) (i+1) hil (e.symm.trans hy)
        omega
      obtain ⟨hn,hs⟩ := hg.rule (r+i) hm (f (i+1))
        ((hf.inside _ hil).trans_le hBC) (eq.symm ▸ hf.edge i hil) fresh
      have ha : Adj (f i) (g (r+i+1)) := eq ▸ hg.edge (r+i) hn
      have hu : ∀ j ≤ i, f j ≠ g (r+i+1) := by
        intro j hj h
        obtain ⟨hjM,e⟩ := ih j (by omega) (by omega)
        have := hg.unique (r+j) hjM (r+i+1) hn (e.trans h)
        omega
      have ht := hf.rule i hil _ ha hu
      exact ⟨hn,le_antisymm hs ht⟩
end

section
variable {B C N x b y : ℕ} {f : ℕ → ℕ}

lemma Trail.bound (hf : Trail B f b) : b < B := by
  have hc : (range (b+1)).card ≤ (range B).card := by
    refine card_le_card_of_injOn f ?_ ?_
    · intro i hi
      exact mem_range.mpr (hf.inside _ (Nat.le_of_lt_succ (mem_range.mp hi)))
    intro i hi j hj
    exact hf.unique i (Nat.le_of_lt_succ (mem_range.mp hi))
      j (Nat.le_of_lt_succ (mem_range.mp hj))
  rw [card_range,card_range] at hc
  exact Nat.lt_of_succ_le hc

lemma Trail.more (hf : Trail B f b) (hy : y < B) (he : Adj (f b) y)
    (fresh : ∀ j ≤ b, f j ≠ y)
    (hmin : ∀ z, Adj (f b) z → (∀ j ≤ b, f j ≠ z) → y ≤ z) :
    ∃ g, Trail B g (b+1) ∧ ∀ j ≤ b, g j = f j := by
  let g := fun i => if i ≤ b then f i else y
  have old : ∀ i ≤ b, g i = f i := fun i h => if_pos h
  have en : g (b+1) = y := if_neg (by omega)
  refine ⟨g,⟨?_,?_,?_,?_⟩,old⟩
  · intro i hi
    by_cases h : i ≤ b
    · rw [old i h]
      exact hf.inside i h
    rwa [show i = b+1 by omega,en]
  · intro i hi j hj eq
    by_cases h : i ≤ b
    · rw [old i h] at eq
      by_cases k : j ≤ b
      · exact hf.unique i h j k (eq.trans (old j k))
      rw [show j = b+1 by omega,en] at eq
      exact (fresh i h eq).elim
    by_cases k : j ≤ b
    · rw [show i = b+1 by omega,en,old j k] at eq
      exact (fresh j k eq.symm).elim
    omega
  · intro i hi
    rw [old i (by omega)]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with l|rfl
    · rw [old (i+1) l]
      exact hf.edge i l
    rwa [en]
  · intro i hi m had hm
    rw [old i (by omega)] at had
    have h : ∀ j ≤ i, f j ≠ m := by
      intro j hj
      rw [← old j (by omega)]
      exact hm j hj
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with l|rfl
    · rw [old (i+1) l]
      exact hf.rule i l m had h
    rw [en]
    exact hmin m had h

/-- On a finite initial segment, a maximal greedy walk from x exists. -/
theorem scan_exists (hx : x < B) : ∃ f b, Scan B f b ∧ f 0 = x := by
  let S := (range B).filter fun b => ∃ f, Trail B f b ∧ f 0 = x
  have hs : S.Nonempty := by
    refine ⟨0,mem_filter.mpr ⟨mem_range.mpr (Nat.zero_le x |>.trans_lt hx),?_⟩⟩
    exact ⟨fun _ => x,⟨fun _ _ => hx, by intros; omega, by intros; omega,
      by intros; omega⟩,rfl⟩
  let b := S.max' hs
  obtain ⟨f,hf,hx'⟩ := (mem_filter.mp (S.max'_mem hs)).2
  refine ⟨f,b,⟨hf.inside,hf.unique,hf.edge,?_⟩,hx'⟩
  intro i hi z hz ha hu
  rcases lt_or_eq_of_le hi with h|h
  · exact ⟨h,hf.rule i h z ha hu⟩
  subst i
  let P := fun y => Adj (f b) y ∧ ∀ j ≤ b, f j ≠ y
  have ex : ∃ y, P y := ⟨z,ha,hu⟩
  have hm := Nat.find_spec ex
  have hy : Nat.find ex < B := (Nat.find_min' ex (show P z from ⟨ha,hu⟩)).trans_lt hz
  obtain ⟨g,hg,h0⟩ := hf.more hy hm.1 hm.2 (fun _ a u => Nat.find_min' ex ⟨a,u⟩)
  have he : b+1 ∈ S := mem_filter.mpr ⟨mem_range.mpr hg.bound,g,hg,(h0 0 (by omega)).trans hx'⟩
  exact (Nat.not_succ_le_self b (le_max' S (b+1) he)).elim
end

section
variable {B C b L M r : ℕ} {f g : ℕ → ℕ} {S : ℕ → Prop}

/-- A greedy path with a prescribed set of obstacles. As for Trail,
the final vertex is free to have unused neighbors. -/
structure Part (B : ℕ) (S : ℕ → Prop) (f : ℕ → ℕ) (L : ℕ) : Prop where
  inside : ∀ i ≤ L, f i < B
  clear : ∀ i ≤ L, ¬ S (f i)
  unique : ∀ i ≤ L, ∀ j ≤ L, f i = f j → i = j
  edge : ∀ i < L, Adj (f i) (f (i+1))
  rule : ∀ i < L, ∀ y, Adj (f i) y → ¬ S y → (∀ j ≤ i, f j ≠ y) → f (i+1) ≤ y

lemma Scan.take_min (hg : Scan C g M) (hr : r ≤ M) {y : ℕ}
    (hy : y < C) (ha : Adj (g r) y) (hu : ∀ i ≤ r, g i ≠ y)
    (hl : ∀ z, Adj (g r) z → (∀ i ≤ r, g i ≠ z) → y ≤ z) :
    r+1 ≤ M ∧ g (r+1) = y := by
  obtain ⟨ht,hle⟩ := hg.rule r hr y hy ha hu
  refine ⟨ht,le_antisymm hle (hl _ (hg.edge r ht) ?_)⟩
  intro i hi he
  have := hg.unique i (hi.trans hr) (r+1) ht he
  omega

def Past (g : ℕ → ℕ) (r y : ℕ) := ∃ i < r, g i = y

lemma past_split {i : ℕ} (h : ∀ j ≤ i, g (r+j) = f j) (y : ℕ) :
    Past g (r+i+1) y ↔ Past g r y ∨ Hit f i y := by
  constructor
  · rintro ⟨j,hj,e⟩
    by_cases hlt : j < r
    · exact Or.inl ⟨j,hlt,e⟩
    right
    refine ⟨j-r,by omega,?_⟩
    rw [← h (j-r) (by omega),Nat.add_sub_of_le (by omega),e]
  rintro (⟨j,hj,e⟩|⟨j,hj,e⟩)
  · exact ⟨j,by omega,e⟩
  exact ⟨r+j,by omega,(h j hj).trans e⟩

lemma past_free {z : ℕ} : ¬ Past g (r+1) z ↔ ∀ i ≤ r, g i ≠ z := by
  simp [Past]

theorem Part.replay (hf : Part B S f L) (hg : Scan C g M)
    (hBC : B ≤ C) (hr : r ≤ M) (hx : g r = f 0)
    (hS : ∀ y < B, Past g r y ↔ S y) :
    ∀ i ≤ L, r+i ≤ M ∧ g (r+i) = f i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    cases i with
    | zero => exact ⟨hr,hx⟩
    | succ i =>
      have old : ∀ j ≤ i, g (r+j) = f j := fun j hj => (ih j (by omega) (by omega)).2
      have hy := hf.inside _ hi
      have eq := old i le_rfl
      rw [← Nat.add_assoc]
      refine hg.take_min (ih i (by omega) (by omega)).1 (hy.trans_le hBC)
        (eq.symm ▸ hf.edge i hi) ?_ ?_
      · rw [← past_free,past_split old,hS _ hy]
        rintro (h|⟨j,hj,e⟩)
        · exact hf.clear _ hi h
        have := hf.unique j (by omega) (i+1) hi e
        omega
      intro z ha hu
      by_cases hz : z < B
      · rw [← past_free,past_split old,hS _ hz,not_or] at hu
        exact hf.rule i hi z (eq ▸ ha) hu.1 (fun j hj e => hu.2 ⟨j,hj,e⟩)
      omega
end

section
variable {d L M r : ℕ} {u g : ℕ → ℕ} {S R : ℕ → Prop}

/-- At the time of leaving a stopped path, the lower layer contains
the path S and the upper layer carries at most a mark R. -/
def Stack (B : ℕ) (S R : ℕ → Prop) (y : ℕ) : Prop :=
  (y < B ∧ S y) ∨ ∃ z, y = B+z ∧ R z

lemma shifted_clear {x : ℕ} (h : ¬ R x) : ¬ Stack (10^d) S R (10^d+x) := by
  rintro (⟨lt,_⟩|⟨z,e,hz⟩)
  · omega
  exact h ((Nat.add_left_cancel e).symm ▸ hz)

theorem Part.above (hu : Part (10^d) R u L)
    (hs : ∀ i < L, S (u i)) :
    Part (2*10^d) (Stack (10^d) S R) (fun i => 10^d+u i) L := by
  refine ⟨?_,fun i hi => shifted_clear (hu.clear i hi),?_,?_,?_⟩
  · intro i hi
    have := hu.inside i hi
    omega
  · intro i hi j hj e
    exact hu.unique i hi j hj (Nat.add_left_cancel e)
  · intro i hi
    exact (translate (hu.inside i hi.le) (hu.inside _ hi)).mpr (hu.edge i hi)
  intro i hi z ha free new
  have hc := hu.inside i hi.le
  have hn := hu.inside (i+1) hi
  by_cases hz : z < 10^d
  · have e := only_down hc hz ha
    exact (free (.inl ⟨hz,e.symm ▸ hs i hi⟩)).elim
  by_cases high : 2*10^d ≤ z
  · omega
  have hz' : z-10^d < 10^d := by omega
  have eq : 10^d+(z-10^d) = z := by omega
  have had : Adj (u i) (z-10^d) := by
    apply (translate hc hz').mp
    rwa [eq]
  have clear : ¬ R (z-10^d) := fun h => free (.inr ⟨_,eq.symm,h⟩)
  have past : ∀ j ≤ i, u j ≠ z-10^d := by
    intro j hj e
    apply new j hj
    rw [e,eq]
  have := hu.rule i hi _ had clear past
  omega

lemma leading_child {x : ℕ} (hx : x < 10^d) : Child x (10^d+x) := by
  have hp : 0 < (10:ℕ)^d := by positivity
  refine ⟨by omega,?_,?_⟩
  · obtain ⟨j,h⟩ := zero_digit hx
    exact ⟨j,h.symm⟩
  intro z ha
  by_cases hz : z < 10^d
  · exact (only_down hx hz ha).ge
  omega
end

section
variable {d L T M r : ℕ} {u f g : ℕ → ℕ} {R : ℕ → Prop}

/-- At the old terminal there is no smaller legal continuation. -/
lemma Scan.lift_terminal (hg : Scan (2*10^d) g M) (hf : Scan (10^d) f L)
    (hr : r ≤ M) (he : g r = f L) (hp : ∀ y, Past g (r+1) y ↔ Stack (10^d) (Hit f L) R y)
    (hu : ¬ R (f L)) :
    r+1 ≤ M ∧ g (r+1) = 10^d+f L := by
  have hc := hf.inside L le_rfl
  refine hg.take_min hr (by omega) (by rw [he];exact zero_digit hc) ?_ ?_
  · rw [← past_free,hp]
    exact shifted_clear hu
  intro z ha fresh
  rw [he] at ha
  by_cases hz : z < 10^d
  · rw [← past_free,hp] at fresh
    have := hf.rule L le_rfl z hz ha
      (fun j hj e => fresh (.inl ⟨hz,j,hj,e⟩))
    exact (lt_irrefl L this.1).elim
  obtain ⟨j,hj,e⟩ := cross_up hc (by omega) ha
  have := Nat.pow_le_pow_right (by decide : 0 < 10) hj
  omega

/-- If the fresh upper path meets an offset not yet in the lower
path, the very next move is down at that offset. -/
theorem Scan.comeback (hg : Scan (2*10^d) g M) (hf : Scan (10^d) f L)
    (hr : r ≤ M) (he : g r = f L) (hp : ∀ y, Past g (r+1) y ↔ Stack (10^d) (Hit f L) R y)
    (hu : Part (10^d) R u T) (ht : u 0 = f L)
    (hprev : ∀ i < T, Hit f L (u i)) (hnew : ¬ Hit f L (u T)) :
    ∃ j ≤ M, g j = u T ∧ ∀ z < 10^d, Past g j z ↔ Hit f L z := by
  obtain ⟨hs,hi⟩ := hg.lift_terminal hf hr he hp (ht ▸ hu.clear 0 (Nat.zero_le _))
  have top := hu.above hprev
  have copy := top.replay hg le_rfl hs (by rw [ht,hi]) (fun y _ => hp y)
  obtain ⟨end_le,end_eq⟩ := copy T le_rfl
  have past : ∀ z < 10^d, Past g (r+1+T+1) z ↔ Hit f L z := by
    intro z hz
    rw [past_split (f:=fun i => 10^d+u i) (fun j hj => (copy j hj).2),hp]
    constructor
    · rintro ((⟨_,h⟩|⟨a,e,_⟩)|⟨i,_,e⟩)
      · exact h
      · omega
      · change 10^d + u i = z at e
        omega
    exact fun h => .inl (.inl ⟨hz,h⟩)
  have hc := hu.inside T le_rfl
  have child : Child (u T) (g (r+1+T)) := end_eq.symm ▸ leading_child hc
  obtain ⟨h,e⟩ := hg.down end_le child (by rw [← past_free,past _ hc];exact hnew)
  exact ⟨_,h,e,past⟩
end

section
variable {d B L M q : ℕ} {f g : ℕ → ℕ} {R : ℕ → Prop}

/-- At the first entry into the lower half, the upper half has no
mark or a single mark just above the entry point. -/
theorem Scan.ground (hg : Scan (2*10^d) g M) :
    ∃ q ≤ M, g q < 10^d ∧ ∃ R : ℕ → Prop, (∀ z, R z → z = g q) ∧
      ∀ y, Past g q y ↔ ∃ z, y = 10^d+z ∧ R z := by
  by_cases h : g 0 < 10^d
  · exact ⟨0,Nat.zero_le _,h,fun _ => False,by simp,by simp [Past]⟩
  let x := g 0-10^d
  have hh := hg.inside 0 (Nat.zero_le _)
  have he : g 0 = 10^d+x := by unfold x;omega
  have hx : x < 10^d := by omega
  have hc : Child x (g 0) := he.symm ▸ leading_child hx
  obtain ⟨hi,hi'⟩ := hg.down (Nat.zero_le _) hc (by
    intro i hi
    rw [show i = 0 by omega]
    exact hc.1.ne')
  change g 1 = x at hi'
  refine ⟨1,hi,by omega,fun z => z = x,by simp [hi'],?_⟩
  intro y
  constructor
  · rintro ⟨i,hi,e⟩
    exact ⟨x,by rw [← e,show i = 0 by omega,he],rfl⟩
  rintro ⟨z,e,rfl⟩
  exact ⟨0,by decide,he.trans e.symm⟩

theorem Scan.lower_copy (hg : Scan (2*B) g M) (hf : Scan B f L)
    (hq : q ≤ M) (he : g q = f 0)
    (hR : ∀ y, Past g q y ↔ ∃ z, y = B+z ∧ R z) :
    (∀ i ≤ L, q+i ≤ M ∧ g (q+i) = f i) ∧
      ∀ y, Past g (q+L+1) y ↔ Stack B (Hit f L) R y := by
  have hd : ∀ j < q, ∀ i ≤ L, g j ≠ f i := by
    intro j hj i hi e
    obtain ⟨z,ez,_⟩ := (hR _).mp ⟨j,hj,e⟩
    have := hf.inside i hi
    omega
  have old := (hf.trail le_rfl).replay hg (by omega) hq le_rfl he hd
  refine ⟨old,?_⟩
  intro y
  rw [past_split (f:=f) (fun j hj => (old j hj).2), hR]
  constructor
  · rintro (hr|hit)
    · exact .inr hr
    obtain ⟨i,hi,e⟩ := hit
    exact .inl ⟨e ▸ hf.inside i hi,i,hi,e⟩
  exact fun h => h.elim (fun a => .inr a.2) .inl
end

/-- Two paths entirely in the original box. The first path starts
at the old endpoint, with the original start optionally blocked.
It ends on its first encounter with a hole. From there the second
path uses only unvisited vertices of the original box. -/
def Repair (B m : ℕ) (f : ℕ → ℕ) (L : ℕ) (R : ℕ → Prop) : Prop :=
  ∃ (u v : ℕ → ℕ) (T U : ℕ),
    Part B R u T ∧ u 0 = f L ∧ (∀ i < T, Hit f L (u i)) ∧
    Part B (Hit f L) v U ∧ v 0 = u T ∧ v U = m

def Fixable (B m : ℕ) : Prop :=
  ∀ f L, Scan B f L → ¬ Hit f L m →
    ∀ R : ℕ → Prop, (∀ z, R z → z = f 0) → Repair B m f L R

/-- Transfer a repair of only the failing starts to all starts in
the doubled box, including arbitrary starts in the upper half. -/
theorem Fixable.double {d m : ℕ} (h : Fixable (10^d) m) : Common (2*10^d) m := by
  intro g M hg
  obtain ⟨q,hq,hx,R,hR,past⟩ := hg.ground
  obtain ⟨f,L,hf,he⟩ := scan_exists hx
  obtain ⟨old,used⟩ := hg.lower_copy hf hq he.symm past
  by_cases hit : Hit f L m
  · obtain ⟨i,hi,e⟩ := hit
    exact ⟨q+i,(old i hi).1,(old i hi).2.trans e⟩
  obtain ⟨u,v,T,U,hu,h0,hprior,hv,hv0,hm⟩ :=
    h f L hf hit R (fun z hz => (hR z hz).trans he.symm)
  have miss : ¬ Hit f L (u T) := hv0 ▸ hv.clear 0 (Nat.zero_le _)
  obtain ⟨hend,eq⟩ := old L le_rfl
  obtain ⟨j,hj,hj0,hprev⟩ := hg.comeback hf hend eq used hu h0 hprior miss
  obtain ⟨hle,heq⟩ := hv.replay hg (by omega) hj (hj0.trans hv0.symm) hprev U le_rfl
  exact ⟨j+U,hle,heq.trans hm⟩

end
end Decimal

theorem OMA.solution : OMA.R_oeis_a261725_R2_H2_R1_H3_R1.H2 := by
  intro d m recover g M hg
  have h : Decimal.Fixable (10^d) m := by
    intro f L hf miss R hr
    obtain ⟨u,v,T,U,hu,h0,hprior,hv,hv0,hm⟩ :=
      recover f L ⟨hf.inside,hf.unique,hf.edge,hf.rule⟩ miss R hr
    refine ⟨u,v,T,U,?_,h0,hprior,?_,hv0,hm⟩
    · exact ⟨hu.1,hu.2.1,hu.2.2.1,hu.2.2.2.1,hu.2.2.2.2⟩
    exact ⟨hv.1,hv.2.1,hv.2.2.1,hv.2.2.2.1,hv.2.2.2.2⟩
  exact h.double g M ⟨hg.1,hg.2.1,hg.2.2.1,hg.2.2.2⟩
